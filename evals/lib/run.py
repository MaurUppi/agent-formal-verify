#!/usr/bin/env python3
# Copyright (c) 2026 Michael Denyer
# SPDX-License-Identifier: GPL-3.0-only
"""Run the end-to-end cases on OpenCode or Pi and grade each run with the harness-neutral checks.

    python3 -I evals/lib/run.py --harness opencode|pi --model <provider/model> [--case NAME]... [--runs N]
        [--out DIR] [--judge CMD]

Each run gets its own directory with home/ (the run's HOME), home/cwd (the workspace) and home/plugin (a copy of
what the npm package ships), so the agent never sees evals/ or a case's files.
"""
import argparse
import json
import os
import pwd
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from fnmatch import fnmatch
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import grade

DEFAULT_ROOT = Path(__file__).resolve().parents[2]
SCAFFOLD_TIMEOUT_SECONDS = 1800
HARNESSES = ("opencode", "pi")
# OpenCode's permission actions for its subagent and question tools, confirmed with `opencode debug agents`, and for
# execute, whose code can create automations that outlive the run. Denying execute takes it out of the agent's tools.
OPENCODE_DENIED = {"question": "deny", "subagent": "deny", "execute": "deny"}


def execution_block(yaml_text):
    """Return the lines of the case's top-level execution: mapping."""
    lines = yaml_text.splitlines()
    for start, line in enumerate(lines):
        if line.rstrip() == "execution:":
            block = []
            for row in lines[start + 1:]:
                if row.strip() and not row.startswith(" "):
                    break
                block.append(row)
            return block
    raise ValueError("case.yaml has no execution: block")


def case_prompt(yaml_text):
    """Return execution.prompt, a `|` block scalar, with its common indent removed and one trailing newline."""
    block = execution_block(yaml_text)
    for i, row in enumerate(block):
        match = re.match(r"^(\s+)prompt:\s*\|\s*$", row)
        if not match:
            continue
        key_indent = len(match.group(1))
        body = []
        for line in block[i + 1:]:
            if line.strip() and len(line) - len(line.lstrip()) <= key_indent:
                break
            body.append(line)
        indents = [len(line) - len(line.lstrip()) for line in body if line.strip()]
        if not indents:
            break
        width = min(indents)
        return "\n".join(line[width:] for line in body).rstrip("\n") + "\n"
    raise ValueError("case.yaml has no execution.prompt block scalar")


def case_timeout(yaml_text):
    for row in execution_block(yaml_text):
        match = re.match(r"^\s+timeout_seconds:\s*(\d+)\s*$", row)
        if match:
            return int(match.group(1))
    raise ValueError("case.yaml has no execution.timeout_seconds")


def real_home():
    return pwd.getpwuid(os.getuid()).pw_dir


def copy_package(root, plugin):
    """Copy what the npm package ships: the entries of package.json files, less its exclusions."""
    package = json.loads((root / "package.json").read_text(encoding="utf8"))
    files = package.get("files", [])
    entries = [name for name in files if not name.startswith("!")]
    excluded = [name[1:].rstrip("/") for name in files if name.startswith("!")]

    def ignore(directory, names):
        base = Path(directory).relative_to(root)
        return [n for n in names if any(fnmatch((base / n).as_posix(), pattern) for pattern in excluded)]

    plugin.mkdir(parents=True)
    shutil.copy2(root / "package.json", plugin / "package.json")
    for name in entries:
        source = root / name.rstrip("/")
        if source.is_dir():
            shutil.copytree(source, plugin / source.name, ignore=ignore)
        elif source.is_file():
            shutil.copy2(source, plugin / source.name)


def agent_env(home):
    """Return the scaffold's and the agent's environment: HOME, PATH and a few settings, never the caller's tokens.

    The agent runs with its tools approved and no sandbox. NODE_USE_SYSTEM_CA and the PI_ settings keep the
    caller's certificate trust and opt-outs for the harnesses. The skills' own TLC_, KANI_ and JAVA settings stay
    out, so every run uses their defaults.
    """
    passed = {
        "TMPDIR": os.environ.get("TMPDIR"),
        "USER": os.environ.get("USER"),
        "LOGNAME": os.environ.get("LOGNAME"),
        "SHELL": os.environ.get("SHELL"),
        "LANG": os.environ.get("LANG"),
        "TERM": os.environ.get("TERM"),
        "NODE_USE_SYSTEM_CA": os.environ.get("NODE_USE_SYSTEM_CA"),
        "PI_OFFLINE": os.environ.get("PI_OFFLINE"),
        "PI_SKIP_VERSION_CHECK": os.environ.get("PI_SKIP_VERSION_CHECK"),
        "PI_TELEMETRY": os.environ.get("PI_TELEMETRY"),
    }
    env = {name: value for name, value in passed.items() if value is not None}
    env["HOME"] = str(home)
    env["PATH"] = f"{home / '.local/bin'}{os.pathsep}{os.environ.get('PATH', '')}"
    return env


def opencode_command(model, prompt):
    return ["opencode", "run", "--standalone", "--format", "json", "--auto", "--model", model, prompt]


def opencode_env(env, home, plugin, real):
    env.update({
        "XDG_CONFIG_HOME": str(home / ".config"),
        "XDG_DATA_HOME": str(Path(real) / ".local/share"),
        "XDG_CACHE_HOME": str(Path(real) / ".cache"),
        "XDG_STATE_HOME": str(Path(real) / ".local/state"),
        "OPENCODE_DISABLE_CLAUDE_CODE": "1",
        "OPENCODE_CONFIG_CONTENT": json.dumps({"plugin": [f"file://{plugin}"], "permission": OPENCODE_DENIED}),
    })
    return env


def pi_prompt_files(real):
    """Return the files in Pi's agent dir that Pi adds to the system prompt whatever flags it is given."""
    agent = Path(real) / ".pi/agent"
    return [str(agent / name) for name in ("SYSTEM.md", "APPEND_SYSTEM.md") if (agent / name).exists()]


def pi_command(model, prompt, plugin, real):
    skills = [arg for name in ("formal-verify", "setup") for arg in ("--skill", str(plugin / "skills" / name))]
    return ["pi", "-p", "--mode", "json", "--model", model, "--agent-dir", str(Path(real) / ".pi/agent"), "--no-session",
            "--no-context-files", "--no-skills", "--no-extensions", "--no-prompt-templates", "--no-themes", "--no-mcp",
            *skills, prompt]


def launch(command, env, workspace, events, stderr, timeout):
    """Run the agent with no stdin and a hard timeout. Return a problem description, or None when it exited normally."""
    with open(events, "wb") as out, open(stderr, "wb") as err:
        try:
            process = subprocess.Popen(command, cwd=workspace, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                       start_new_session=True)
        except OSError as error:
            return f"could not start {command[0]}: {error}"
        try:
            process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            return f"timed out after {timeout} seconds"
    return None if process.returncode == 0 else f"exited with status {process.returncode}"


def run_case(root, name, harness, model, out_dir, judge, real):
    """Run one case once. Return (run directory, problem or None)."""
    case_dir = root / "evals" / name
    yaml_text = (case_dir / "case.yaml").read_text(encoding="utf8")
    prompt, timeout = case_prompt(yaml_text).rstrip("\n"), case_timeout(yaml_text)
    run_dir = Path(tempfile.mkdtemp(prefix=f"{name}-{harness}-", dir=out_dir))
    home, workspace, plugin = run_dir / "home", run_dir / "home/cwd", run_dir / "home/plugin"
    workspace.mkdir(parents=True)
    (home / ".local/bin").mkdir(parents=True)
    copy_package(root, plugin)
    env = agent_env(home)
    with open(run_dir / "scaffold.log", "wb") as log:
        try:
            scaffold = subprocess.run(["bash", str(case_dir / "scaffold.sh")], check=False, cwd=workspace, env=env, stdin=subprocess.DEVNULL,
                                      stdout=log, stderr=subprocess.STDOUT, timeout=SCAFFOLD_TIMEOUT_SECONDS)
        except subprocess.TimeoutExpired:
            return run_dir, f"scaffold.sh timed out; see {run_dir / 'scaffold.log'}"
    if scaffold.returncode != 0:
        return run_dir, f"scaffold.sh exited with status {scaffold.returncode}; see {run_dir / 'scaffold.log'}"
    if harness == "opencode":
        command, env = opencode_command(model, prompt), opencode_env(env, home, plugin, real)
    else:
        command = pi_command(model, prompt, plugin, real)
    problem = launch(command, env, workspace, run_dir / "events.jsonl", run_dir / "stderr.txt", timeout)
    with open(run_dir / "events.jsonl", encoding="utf8", errors="replace") as handle:
        results, run = grade.grade(case_dir, harness, handle, str(workspace), judge)
    print(f"== {name} ({harness}, {model})")
    print("\n".join(grade.report(results, run)))
    (run_dir / "grades.json").write_text(json.dumps(grade.document(harness, results, run), indent=2) + "\n", encoding="utf8")
    return run_dir, problem


def case_names(root, wanted):
    available = sorted(p.parent.name for p in (root / "evals").glob("*/case.yaml"))
    unknown = [name for name in wanted if name not in available]
    if unknown:
        raise grade.UsageError(f"unknown case {', '.join(unknown)}; available: {', '.join(available)}")
    return wanted or available


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--harness", required=True, choices=HARNESSES)
    parser.add_argument("--model", required=True)
    parser.add_argument("--case", action="append", default=[])
    parser.add_argument("--runs", type=int, default=1)
    parser.add_argument("--out")
    parser.add_argument("--judge")
    parser.add_argument("--root", default=str(DEFAULT_ROOT), help="repository root holding evals/ and the package files")
    parser.add_argument("--real-home", default=real_home(), help="home directory that holds the agent's credentials")
    try:
        args = parser.parse_args(argv)
    except SystemExit:
        return 2
    root = Path(args.root)
    try:
        names = case_names(root, args.case)
    except grade.UsageError as error:
        print(f"run.py: {error}", file=sys.stderr)
        return 2
    prompt_files = pi_prompt_files(args.real_home) if args.harness == "pi" else []
    if prompt_files:
        print(f"run.py: Pi would add {' and '.join(prompt_files)} to every run's system prompt; move them aside first",
              file=sys.stderr)
        return 2
    out_dir =Path(args.out) if args.out else Path(tempfile.mkdtemp(prefix="afv-harness-"))
    out_dir.mkdir(parents=True, exist_ok=True)
    status = 0
    for name in names:
        for _ in range(args.runs):
            run_dir, problem = run_case(root, name, args.harness, args.model, out_dir, args.judge, args.real_home)
            print(f"RUN {run_dir}")
            if problem:
                print(f"PROBLEM {name}: {problem}", file=sys.stderr)
                status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
