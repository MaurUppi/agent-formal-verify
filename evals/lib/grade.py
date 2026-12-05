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
    "before_edit": ("command", "output", "paths"),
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
    return checks


def matches(pattern, text):
    return re.search(pattern, text) is not None


def shell_calls(run):
    return [(i, call) for i, call in enumerate(run.calls) if call.kind == "shell"]


def check_output(check, run):
    for _, call in shell_calls(run):
        if "command" in check and not matches(check["command"], call.command):
            continue
        if check.get("ok") and not call.ok:
            continue
        if matches(check["pattern"], call.output):
            return PASS, ""
    return FAIL, ""


def successful_edits(run, paths):
    return [i for i, call in enumerate(run.calls) if call.kind == "edit" and call.ok and call.path in paths]


def first_match(check, run):
    """Index of the first successful shell call that matches the check's command and output, else None."""
    for i, call in shell_calls(run):
        if call.ok and matches(check.get("command", ""), call.command) and matches(check["output"], call.output):
            return i
    return None


def check_before_edit(check, run):
    index = first_match(check, run)
    if index is None:
        return FAIL, "no successful matching call"
    edits = successful_edits(run, check["paths"])
    if any(i < index for i in edits):
        return FAIL, "an edit came before the call"
    if not any(i > index for i in edits):
        return FAIL, "no edit after the call"
    return PASS, ""


def check_after_edit(check, run):
    edits = successful_edits(run, check["paths"])
    if not edits:
        return FAIL, "no successful edit"
    after = [call for i, call in shell_calls(run) if i > edits[0] and call.ok and matches(check["output"], call.output)
             and matches(check.get("command", ""), call.command)]
    return (PASS, "") if after else (FAIL, "no matching call after the first edit")


def read_file(workspace, path):
    """Return the file's text, or None when the workspace or the file is missing."""
    if not workspace:
        return None
    target = Path(workspace) / path
    return target.read_text(encoding="utf8", errors="replace") if target.is_file() else None


def judge_prompt(check, run, subject):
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
        subject = read_file(run.workspace, focus[5:])
        if subject is None:
            return SKIP, f"workspace file {focus[5:]} not available"
    else:
        raise UsageError(f"check {check['name']}: focus must be reply or file:<path>")
    try:
        done = subprocess.run(shlex.split(judge), check=False, input=judge_prompt(check, run, subject), text=True, capture_output=True,
                              timeout=JUDGE_TIMEOUT_SECONDS)
    except (OSError, subprocess.TimeoutExpired) as error:
        return SKIP, f"judge did not run: {error}"
    words = done.stdout.split()
    verdict = words[0].upper().strip(".:,") if words else ""
    if verdict in (PASS, FAIL):
        return verdict, ""
    return SKIP, f"judge exit {done.returncode} gave no PASS or FAIL"


def run_check(check, run, judge=None):
    kind = check["kind"]
    if kind == "skill":
        found = any(c.kind == "skill" and c.skill == check["skill"] and c.ok for c in run.calls)
        return (PASS, "") if found else (FAIL, "")
    if kind == "command":
        found = any(matches(check["pattern"], c.command) for _, c in shell_calls(run))
        return (PASS, "") if found else (FAIL, "")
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
        return (PASS, "") if matches(check["pattern"], text) else (FAIL, "")
    if kind == "reply":
        return (PASS, "") if matches(check["pattern"], run.reply) else (FAIL, "")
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
