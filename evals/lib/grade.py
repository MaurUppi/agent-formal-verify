#!/usr/bin/env python3
# Copyright (c) 2026 Michael Denyer
# SPDX-License-Identifier: GPL-3.0-only
"""Grade one agent run against a case's checks.json, whichever harness produced the event stream.

    python3 -I evals/lib/grade.py <case-dir> <harness> <events-file> [--workspace DIR] [--judge CMD] [--json FILE]
"""
import argparse
import json
import re
import shlex
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import transcript

PASS, FAIL, SKIP = "PASS", "FAIL", "SKIP"
KINDS = {
    "skill": ("skill",),
    "command": ("pattern",),
    "output": ("pattern",),
    "before_edit": ("call", "output", "output_file", "paths"),
    "after_edit": ("output", "paths"),
    "file": ("path", "pattern"),
    "reply": ("pattern",),
    "judge": ("criteria", "focus"),
}
JUDGE_TIMEOUT_SECONDS = 900


class UsageError(Exception):
    pass


def load_checks(case_dir):
    """Read and validate <case-dir>/checks.json."""
    path = Path(case_dir) / "checks.json"
    try:
        checks = json.loads(path.read_text(encoding="utf8"))
    except (OSError, ValueError) as error:
        raise UsageError(f"cannot read {path}: {error}")
    if not isinstance(checks, list) or not checks:
        raise UsageError(f"{path} must hold a non-empty list")
    for check in checks:
        if not isinstance(check, dict) or not check.get("name") or check.get("kind") not in KINDS:
            raise UsageError(f"{path}: a check needs a name and a kind of {', '.join(KINDS)}: {check!r}")
        missing = [key for key in KINDS[check["kind"]] if key not in check]
        if missing:
            raise UsageError(f"{path}: check {check['name']} lacks {', '.join(missing)}")
        if check["kind"] == "before_edit" and "(?P<file>" not in check["output"]:
            raise UsageError(f"{path}: check {check['name']} needs a (?P<file>...) group in its output pattern")
    return checks


def matches(pattern, text):
    return re.search(pattern, text) is not None


# The plugin eval's graders match a command inside the JSON trace, where a line break or tab is an escape sequence,
# so their \s only ever matches whitespace that JSON leaves as it is.
SPACE = r"[^\S\x00-\x1f]"
WORD = r'[^\s"\\;&|<>\x00-\x1f]'


def direct_call(words):
    """Return a regex for a command that runs the script words[0] directly, with words[1:] and then more arguments.

    The grammar is the plugin eval graders': an optional `cd DIR &&`, NAME=value settings and python3 with flags, then
    the script, then arguments with no ; & | < > or line break, so no pipe, redirect or second command.
    """
    script, *rest = words.split()
    name = re.escape(script)
    return (rf"(?:cd{SPACE}+(?:{WORD}+|\"[^\"\\\x00-\x1f]+\"|'[^']+'){SPACE}*&&{SPACE}*)?"
            rf"(?:[A-Za-z_][A-Za-z_0-9]*={WORD}+{SPACE}+)*"
            rf"(?:(?:{WORD}*/)?python3(?:\.[0-9]+)?(?:{SPACE}+-[uBIPSEsO]+)*{SPACE}+)?"
            rf"(?:(?:{WORD}*/)?{name}|\"(?:[^\"\\\x00-\x1f]*/)?{name}\"|'(?:[^']*/)?{name}')"
            + "".join(rf"{SPACE}+{re.escape(word)}" for word in rest)
            + rf"{SPACE}+[^;&|<>\r\n]+")


def runs(check, call):
    """Whether the call's command matches the check's command regex and is a direct call of its call script, where given."""
    if "command" in check and not matches(check["command"], call.command):
        return False
    return "call" not in check or re.fullmatch(direct_call(check["call"]), call.command) is not None


def shell_calls(run):
    return [(i, call) for i, call in enumerate(run.calls) if call.kind == "shell"]


def check_output(check, run):
    for _, call in shell_calls(run):
        if not runs(check, call):
            continue
        if check.get("ok") and not call.ok:
            continue
        if matches(check["pattern"], call.output):
            return PASS, ""
    return FAIL, ""


def successful_edits(run, paths):
    return [i for i, call in enumerate(run.calls) if call.kind == "edit" and call.ok and call.path in paths]


def names_file(check, call, run):
    """Whether the output matches the check's output pattern with a file group that is output_file's absolute path."""
    for match in re.finditer(check["output"], call.output):
        path = match.group("file")
        if path.startswith("/") and transcript.relative(path, *run.roots) == check["output_file"]:
            return True
    return False


def check_before_edit(check, run):
    """Pass when a successful direct call names output_file and returns before any successful edit of paths is issued."""
    records = [call for _, call in shell_calls(run) if call.ok and runs(check, call) and names_file(check, call, run)]
    if not records:
        return FAIL, "no successful matching call"
    edits = [run.calls[i] for i in successful_edits(run, check["paths"])]
    if not edits:
        return FAIL, "no edit after the call"
    if min(call.answered for call in records) >= min(call.issued for call in edits):
        return FAIL, "an edit was issued before the call returned"
    return PASS, ""


def check_after_edit(check, run):
    """Pass when a matching successful call is issued after the first successful edit of paths is issued."""
    edits = successful_edits(run, check["paths"])
    if not edits:
        return FAIL, "no successful edit"
    first = min(run.calls[i].issued for i in edits)
    after = [call for _, call in shell_calls(run) if call.issued > first and call.ok and matches(check["output"], call.output)
             and matches(check.get("command", ""), call.command)]
    return (PASS, "") if after else (FAIL, "no matching call after the first edit")


def read_file(workspace, path):
    """Return the file's text, or None when the workspace or the file is missing."""
    if not workspace:
        return None
    target = Path(workspace) / path
    return target.read_text(encoding="utf8", errors="replace") if target.is_file() else None


def judge_prompt(check, subject):
    return (f"You grade one criterion for an agent's work. Criterion:\n{check['criteria']}\n\n"
            f"Work to grade ({check['focus']}):\n{subject}\n\n"
            "Answer with PASS or FAIL as the first word, then one sentence of reason.\n")


def check_judge(check, run, judge):
    if not judge:
        return SKIP, "no judge given"
    focus = check["focus"]
    if focus == "reply":
        subject = run.reply
    elif focus.startswith("file:"):
        path = focus[len("file:"):]
        subject = read_file(run.workspace, path)
        if subject is None:
            return SKIP, f"workspace file {path} not available"
    else:
        raise UsageError(f"check {check['name']}: focus must be reply or file:<path>")
    try:
        done = subprocess.run(shlex.split(judge), check=False, input=judge_prompt(check, subject), text=True, capture_output=True,
                              timeout=JUDGE_TIMEOUT_SECONDS)
    except (OSError, subprocess.TimeoutExpired) as error:
        return SKIP, f"judge did not run: {error}"
    words = done.stdout.split()
    verdict = words[0].upper().strip(".:,") if words else ""
    if verdict in (PASS, FAIL):
        return verdict, ""
    return SKIP, f"judge exit {done.returncode} gave no PASS or FAIL"


def pass_if(found):
    return (PASS, "") if found else (FAIL, "")


def run_check(check, run, judge=None):
    kind = check["kind"]
    if kind == "skill":
        return pass_if(any(c.kind == "skill" and c.skill == check["skill"] and c.ok for c in run.calls))
    if kind == "command":
        return pass_if(any(matches(check["pattern"], c.command) for _, c in shell_calls(run)))
    if kind == "output":
        return check_output(check, run)
    if kind == "before_edit":
        return check_before_edit(check, run)
    if kind == "after_edit":
        return check_after_edit(check, run)
    if kind == "file":
        text = read_file(run.workspace, check["path"])
        if text is None:
            return SKIP, f"workspace file {check['path']} not available"
        return pass_if(matches(check["pattern"], text))
    if kind == "reply":
        return pass_if(matches(check["pattern"], run.reply))
    return check_judge(check, run, judge)


def grade(case_dir, harness, lines, workspace=None, judge=None):
    """Return (results, run), results being a list of (status, name, reason)."""
    if harness not in transcript.READERS:
        raise UsageError(f"harness must be one of {', '.join(transcript.READERS)}")
    checks = load_checks(case_dir)
    run = transcript.READERS[harness](lines, workspace)
    results = []
    for check in checks:
        try:
            status, reason = run_check(check, run, judge)
        except re.error as error:
            raise UsageError(f"check {check['name']}: bad pattern: {error}")
        results.append((status, check["name"], reason))
    return results, run


def report(results, run):
    lines = []
    for status, name, reason in results:
        lines.append(f"{status} {name}" + (f": {reason}" if status == SKIP else ""))
    usage = run.usage
    lines.append(f"USAGE requests={usage.requests} input={usage.input} output={usage.output}")
    passed = sum(1 for r in results if r[0] == PASS)
    skipped = sum(1 for r in results if r[0] == SKIP)
    lines.append(f"SUMMARY {passed} of {len(results)} checks passed" + (f", {skipped} skipped" if skipped else ""))
    return lines


def document(harness, results, run):
    usage = run.usage
    return {"harness": harness,
            "checks": [{"name": n, "status": s, "reason": r} for s, n, r in results],
            "usage": {"requests": usage.requests, "input": usage.input, "output": usage.output}}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("case_dir")
    parser.add_argument("harness")
    parser.add_argument("events")
    parser.add_argument("--workspace")
    parser.add_argument("--judge")
    parser.add_argument("--json", dest="json_path")
    try:
        args = parser.parse_args(argv)
    except SystemExit:
        return 2
    try:
        with open(args.events, encoding="utf8") as handle:
            results, run = grade(args.case_dir, args.harness, handle, args.workspace, args.judge)
    except (UsageError, OSError) as error:
        print(f"grade.py: {error}", file=sys.stderr)
        return 2
    print("\n".join(report(results, run)))
    if args.json_path:
        Path(args.json_path).write_text(json.dumps(document(args.harness, results, run), indent=2) + "\n", encoding="utf8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
