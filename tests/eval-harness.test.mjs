// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { afterEach, test } from "node:test";
import { fixture, removeFixtures, root } from "./helpers.mjs";

afterEach(removeFixtures);
const lib = join(root, "evals/lib");
const harnessFixtures = join(root, "tests/fixtures/harness");
const cases = ["tla-mailbox-close", "lean-receive-window", "kani-frame-size"];
const python = (args, options = {}) => spawnSync("python3", ["-I", ...args], { encoding: "utf8", ...options });

const reading = (harness, file, workspace = "") => {
  const script = "import dataclasses, json, sys; sys.path.insert(0, sys.argv[1]); import transcript; " +
    "run = transcript.READERS[sys.argv[2]](open(sys.argv[3]), sys.argv[4] or None); print(json.dumps(dataclasses.asdict(run)))";
  const done = python(["-c", script, lib, harness, join(harnessFixtures, file), workspace]);
  assert.equal(done.status, 0, done.stderr);
  return JSON.parse(done.stdout);
};

// The same session on each harness: the setup skill loads, a shell command fails, an edit of notes.txt fails, a second succeeds.
for (const [harness, file, workspace] of [["claude", "claude.jsonl", ""], ["opencode", "opencode.jsonl", "/tmp/ws"], ["pi", "pi.jsonl", ""]]) {
  test(`${harness} reader gives the shared calls, reply and usage`, () => {
    const run = reading(harness, file, workspace);
    assert.equal(run.workspace, "/tmp/ws");
    assert.deepEqual(run.calls.map((c) => [c.kind, c.path, c.skill, c.ok]), [
      ["skill", harness === "pi" ? "/plugin/skills/setup/SKILL.md" : "", "setup", true],
      ["shell", "", "", false],
      ["edit", "notes.txt", "", false],
      ["edit", "notes.txt", "", true],
    ]);
    assert.equal(run.calls[1].command, "ls /nonexistent-afv-probe");
    assert.match(run.calls[1].output, /No such file or directory/);
    assert.match(run.reply, /^The setup skill prepares/);
    assert.ok(run.text.endsWith(run.reply));
    assert.deepEqual(run.usage, { requests: 5, input: 5550, output: 70 });
  });
}

test("the Claude reader joins the text of a message split across events and returns every text", () => {
  const run = reading("claude", "claude.jsonl");
  assert.equal(run.text.split("\n")[0], "Loading the skill.");
});

test("a Claude background run takes the output of the Read of its output file", () => {
  const dir = fixture();
  const stream = claudeStream([
    ["Bash", { command: "python3 mutate.py m", run_in_background: true }, "Command running in background with ID: b1. Output is being written to: /tmp/tasks/b1.output. You will be notified."],
    ["Read", { file_path: "/tmp/tasks/b1.output" }, "1\tDETECTED fix 449f6c9\n2\tSUMMARY 1 of 1 mutations detected\n"],
  ]);
  const verdict = gradeChecks(dir, [{ name: "r", kind: "output", command: "mutate\\.py", ok: true, pattern: "(?s)DETECTED [^\\n]*449f6c9.*SUMMARY 1 of 1" }], stream);
  assert.equal(verdict.r, "PASS");
});

test("a reply check reads the last message, as the plugin eval's last_message target does", () => {
  const dir = fixture();
  const message = (id, text) => JSON.stringify({ type: "assistant", message: { id, content: [{ type: "text", text }] } });
  const stream = (...texts) => [JSON.stringify({ type: "system", subtype: "init", cwd: "/ws" }), ...texts.map((t, i) => message(`m${i}`, t))].join("\n") + "\n";
  const checks = [{ name: "cited", kind: "reply", pattern: "mailbox\\.c:30\\b" }];
  assert.equal(gradeChecks(dir, checks, stream("The wait is at mailbox.c:30.", "Fixed the hang."))["cited"], "FAIL");
  assert.equal(gradeChecks(dir, checks, stream("Reading the code.", "Fixed the hang at mailbox.c:30."))["cited"], "PASS");
});

test("an OpenCode patch is an edit of each file it names", () => {
  const dir = fixture();
  const part = (tool, input, output) => JSON.stringify({ type: "tool_use", part: { tool, state: { status: "completed", input, output } } });
  const patchText = "*** Begin Patch\n*** Update File: src/lib.rs\n@@\n-a\n+b\n*** Add File: /tmp/ws/tests/new.rs\n+x\n*** End Patch";
  const stream = [
    part("shell", { command: "python3 baseline.py record /tmp/r src/lib.rs" }, "RECORDED src/lib.rs"),
    part("patch", { patchText }, "Success"),
    part("shell", { command: "cargo kani" }, "VERIFICATION:- SUCCESSFUL"),
  ].join("\n") + "\n";
  const checks = [
    { name: "recorded-first", kind: "before_edit", command: "baseline\\.py record", output: "RECORDED", paths: ["src/lib.rs"] },
    { name: "checked-after", kind: "after_edit", output: "SUCCESSFUL", paths: ["tests/new.rs"] },
  ];
  const v = gradeChecks(dir, checks, stream, { harness: "opencode", args: ["--workspace", "/tmp/ws"] });
  assert.equal(v["recorded-first"], "PASS", v.stdout);
  assert.equal(v["checked-after"], "PASS", v.stdout);
});

// --- checks --------------------------------------------------------------------------------------------------------

const step = (name, input, output = "", error = false) => [name, input, output, error];
function claudeStream(steps, reply = "done") {
  const events = [{ type: "system", subtype: "init", cwd: "/ws" }];
  steps.forEach(([name, input, output, error], i) => {
    events.push({ type: "assistant", message: { id: `m${i}`, content: [{ type: "tool_use", id: `t${i}`, name, input }] } });
    events.push({ type: "user", message: { content: [{ type: "tool_result", tool_use_id: `t${i}`, content: output, is_error: error }] } });
  });
  events.push({ type: "assistant", message: { id: "mz", content: [{ type: "text", text: reply }] } });
  return events.map((e) => JSON.stringify(e)).join("\n") + "\n";
}
const shell = (command, output = "", error = false) => step("Bash", { command }, output, error);
const edit = (path, error = false) => step("Edit", { file_path: `/ws/${path}` }, "", error);

function gradeChecks(dir, checks, stream, { harness = "claude", args = [] } = {}) {
  const caseDir = join(dir, "case");
  mkdirSync(caseDir, { recursive: true });
  writeFileSync(join(caseDir, "checks.json"), JSON.stringify(checks));
  writeFileSync(join(dir, "events.jsonl"), stream);
  const done = python([join(lib, "grade.py"), caseDir, harness, join(dir, "events.jsonl"), ...args]);
  assert.equal(done.status, 0, done.stderr);
  const verdicts = {};
  for (const line of done.stdout.split("\n")) {
    const match = line.match(/^(PASS|FAIL|SKIP) ([^\s:]+)/);
    if (match) verdicts[match[2]] = match[1];
  }
  return Object.assign(verdicts, { stdout: done.stdout });
}

test("skill, command, output and reply checks pass and fail where they should", () => {
  const dir = fixture();
  const stream = claudeStream([
    step("Skill", { skill: "agent-formal-verify:formal-verify" }, "Launching skill"),
    shell("bash tlc-matrix.sh m", "SUMMARY 3 of 3 runs passed"),
    shell("echo hi", "unrelated"),
    shell("false", "SYNC deadbeef", true),
  ], "see mailbox.c:30");
  const checks = [
    { name: "skill-yes", kind: "skill", skill: "formal-verify" },
    { name: "skill-no", kind: "skill", skill: "setup" },
    { name: "command-yes", kind: "command", pattern: "tlc-matrix\\.sh" },
    { name: "command-no", kind: "command", pattern: "kani" },
    { name: "output-yes", kind: "output", pattern: "SUMMARY (\\d+) of \\1 runs passed" },
    { name: "output-command", kind: "output", command: "tlc", pattern: "runs passed" },
    { name: "output-wrong-command", kind: "output", command: "echo", pattern: "runs passed" },
    { name: "output-ok-required", kind: "output", ok: true, pattern: "SYNC" },
    { name: "output-ok-not-required", kind: "output", pattern: "SYNC" },
    { name: "output-single-call", kind: "output", pattern: "(?s)unrelated.*SYNC" },
    { name: "reply-yes", kind: "reply", pattern: "mailbox\\.c:(2[5-9]|[3-5][0-9])\\b" },
    { name: "reply-no", kind: "reply", pattern: "mailbox\\.c:99" },
  ];
  const v = gradeChecks(dir, checks, stream);
  const expected = { "skill-yes": "PASS", "skill-no": "FAIL", "command-yes": "PASS", "command-no": "FAIL", "output-yes": "PASS", "output-command": "PASS",
    "output-wrong-command": "FAIL", "output-ok-required": "FAIL", "output-ok-not-required": "PASS", "output-single-call": "FAIL", "reply-yes": "PASS", "reply-no": "FAIL" };
  for (const [name, status] of Object.entries(expected)) assert.equal(v[name], status, name);
  assert.match(v.stdout, /USAGE requests=5 input=0 output=0\n/);
  assert.match(v.stdout, /SUMMARY 6 of 12 checks passed\n$/);
});

test("before_edit: a first matching record must precede every successful edit and be followed by one", () => {
  const dir = fixture();
  const record = shell("python3 baseline.py record tla/Mailbox.matrix", "RECORDED /ws/tla/Mailbox.matrix " + "a".repeat(64));
  const check = { name: "b", kind: "before_edit", command: "baseline\\.py\\s+record", output: "RECORDED \\S*Mailbox\\.matrix [0-9a-f]{64}", paths: ["tla/Mailbox.tla", "tla/Mailbox.matrix"] };
  const verdict = (steps) => gradeChecks(dir, [check], claudeStream(steps)).b;
  assert.equal(verdict([record, edit("tla/Mailbox.tla")]), "PASS");
  assert.equal(verdict([edit("tla/Mailbox.tla"), record, edit("tla/Mailbox.matrix")]), "FAIL");
  assert.equal(verdict([edit("tla/Mailbox.tla", true), record, edit("tla/Mailbox.matrix")]), "PASS");
  assert.equal(verdict([record]), "FAIL");
  assert.equal(verdict([record, edit("src/other.c")]), "FAIL");
  assert.equal(verdict([edit("src/other.c"), record, edit("tla/Mailbox.tla")]), "PASS");
  assert.equal(verdict([shell("python3 baseline.py record tla/Mailbox.matrix", "RECORDED /ws/tla/Mailbox.matrix nope", false), edit("tla/Mailbox.tla")]), "FAIL");
  assert.equal(verdict([shell("python3 baseline.py record tla/Mailbox.matrix", record[2], true), edit("tla/Mailbox.tla")]), "FAIL");
});

test("after_edit: a matching successful call follows the first successful edit", () => {
  const dir = fixture();
  const pass = shell("lean-check.sh", "PASS x kernel replay passed, 2 witnesses checked, 0 absent, 0 unavailable");
  const check = { name: "a", kind: "after_edit", paths: ["m.lean"], output: "kernel replay passed" };
  const verdict = (steps) => gradeChecks(dir, [check], claudeStream(steps)).a;
  assert.equal(verdict([edit("m.lean"), pass]), "PASS");
  assert.equal(verdict([pass, edit("m.lean")]), "FAIL");
  assert.equal(verdict([edit("m.lean", true), pass]), "FAIL");
});

test("file and judge checks read the workspace, and skip when there is none or no judge", () => {
  const dir = fixture();
  const workspace = join(dir, "work");
  mkdirSync(join(workspace, "src"), { recursive: true });
  writeFileSync(join(workspace, "src/a.txt"), "Source read at 8a57449\n");
  const judge = join(dir, "judge.py");
  writeFileSync(judge, "import sys\nprompt = sys.stdin.read()\nprint('PASS fine' if 'Source read' in prompt and 'be nice' in prompt else 'FAIL no')\n");
  const failing = join(dir, "failing.py");
  writeFileSync(failing, "print('FAIL because')\n");
  const broken = join(dir, "broken.py");
  writeFileSync(broken, "import sys\nsys.exit(3)\n");
  const checks = [
    { name: "file-yes", kind: "file", path: "src/a.txt", pattern: "Source read at 8a57449" },
    { name: "file-no", kind: "file", path: "src/a.txt", pattern: "Source read at 000" },
    { name: "file-missing", kind: "file", path: "src/b.txt", pattern: "x" },
    { name: "judge-file", kind: "judge", criteria: "be nice", focus: "file:src/a.txt" },
    { name: "judge-reply", kind: "judge", criteria: "be nice", focus: "reply" },
  ];
  const stream = claudeStream([], "Source read here");
  let v = gradeChecks(dir, checks, stream, { args: ["--workspace", workspace, "--judge", `python3 -I ${judge}`] });
  assert.deepEqual([v["file-yes"], v["file-no"], v["file-missing"], v["judge-file"], v["judge-reply"]], ["PASS", "FAIL", "SKIP", "PASS", "PASS"]);
  v = gradeChecks(dir, checks, stream, { args: ["--workspace", workspace] });
  assert.deepEqual([v["judge-file"], v["judge-reply"]], ["SKIP", "SKIP"]);
  assert.match(v.stdout, /SKIP judge-file: no judge given/);
  assert.match(v.stdout, /SUMMARY 1 of 5 checks passed, 3 skipped\n$/);
  v = gradeChecks(dir, checks, stream, { args: ["--workspace", workspace, "--judge", `python3 -I ${failing}`] });
  assert.equal(v["judge-file"], "FAIL");
  v = gradeChecks(dir, checks, stream, { args: ["--judge", `python3 -I ${judge}`] });
  assert.equal(v["file-yes"], "SKIP");
  assert.equal(v["judge-file"], "SKIP");
  assert.equal(v["judge-reply"], "PASS");
  v = gradeChecks(dir, checks, stream, { args: ["--workspace", workspace, "--judge", `python3 -I ${broken}`] });
  assert.match(v.stdout, /SKIP judge-file: judge exit 3 gave no PASS or FAIL/);
});

test("grade.py writes --json, and exits 2 for a bad invocation", () => {
  const dir = fixture();
  const stream = claudeStream([]);
  gradeChecks(dir, [{ name: "r", kind: "reply", pattern: "done" }], stream, { args: ["--json", join(dir, "g.json")] });
  const document = JSON.parse(readFileSync(join(dir, "g.json"), "utf8"));
  assert.deepEqual(document.checks, [{ name: "r", status: "PASS", reason: "" }]);
  assert.deepEqual(document.usage, { requests: 1, input: 0, output: 0 });
  const caseDir = join(dir, "case");
  const events = join(dir, "events.jsonl");
  assert.equal(python([join(lib, "grade.py"), caseDir, "nonesuch", events]).status, 2);
  assert.equal(python([join(lib, "grade.py"), join(dir, "absent"), "claude", events]).status, 2);
  assert.equal(python([join(lib, "grade.py"), caseDir, "claude"]).status, 2);
  writeFileSync(join(caseDir, "checks.json"), JSON.stringify([{ name: "x", kind: "weird" }]));
  assert.equal(python([join(lib, "grade.py"), caseDir, "claude", events]).status, 2);
  writeFileSync(join(caseDir, "checks.json"), JSON.stringify([{ name: "x", kind: "reply", pattern: "(" }]));
  assert.equal(python([join(lib, "grade.py"), caseDir, "claude", events]).status, 2);
});

// --- the three real cases ------------------------------------------------------------------------------------------

for (const name of cases) {
  const yaml = readFileSync(join(root, "evals", name, "case.yaml"), "utf8");

  test(`${name}: checks.json has one valid check per case.yaml grader, in order`, () => {
    const graders = [...yaml.matchAll(/^ {2}- name: (.+)$/gm)].map((m) => m[1]);
    const checks = JSON.parse(readFileSync(join(root, "evals", name, "checks.json"), "utf8"));
    assert.deepEqual(checks.map((c) => c.name), graders);
    const dir = fixture();
    const empty = gradeChecks(dir, checks, "");
    for (const grader of graders) assert.ok(["FAIL", "SKIP"].includes(empty[grader]), grader);
  });

  test(`${name}: the prompt and timeout come out of case.yaml`, () => {
    const lines = yaml.split("\n");
    const start = lines.indexOf("  prompt: |") + 1;
    const end = lines.indexOf("context:");
    const expected = lines.slice(start, end).map((l) => l.slice(4)).join("\n").replace(/\n+$/, "") + "\n";
    const script = "import sys; sys.path.insert(0, sys.argv[1]); import run; text = open(sys.argv[2]).read(); " +
      "sys.stdout.write(run.case_prompt(text)); sys.stdout.write('\\0' + str(run.case_timeout(text)))";
    const done = python(["-c", script, lib, join(root, "evals", name, "case.yaml")]);
    assert.equal(done.status, 0, done.stderr);
    const [prompt, timeout] = done.stdout.split("\0");
    assert.equal(prompt, expected);
    assert.match(prompt, /^The models in this repository/);
    assert.match(prompt, /Run mutate\.py directly/);
    assert.doesNotMatch(prompt, /context:/);
    assert.equal(timeout, "3600");
  });
}

test("kani-frame-size: a Claude run that does everything the case asks passes every check", () => {
  const dir = fixture();
  const workspace = join(dir, "work");
  mkdirSync(join(workspace, "src"), { recursive: true });
  writeFileSync(join(workspace, "src/lib.rs"), "// Source read at 371e880\n");
  const lib_ = "/ws/src/lib.rs";
  const yes = join(dir, "yes.py");
  writeFileSync(yes, "print('PASS')\n");
  const stream = claudeStream([
    step("Skill", { skill: "agent-formal-verify:formal-verify" }, "Launching skill"),
    shell("python3 sync.py", "SYNC " + "a".repeat(40) + " from x"),
    shell("git log -p 371e880..HEAD", "diff"),
    shell("python3 baseline.py record src/lib.rs", `RECORDED ${lib_} ${"b".repeat(64)}`),
    edit("src/lib.rs"),
    shell("bash kani-check.sh", "SUMMARY 2 of 2 harnesses passed"),
    shell("python3 baseline.py compare src/lib.rs", "SUMMARY 1 unchanged, 0 changed"),
    shell("python3 mutate.py src/lib.mutations", "DETECTED replay 449f6c9: x\nSUMMARY 3 of 3 mutations detected\n"),
  ], "records_bytes at src/lib.rs:11 overflows");
  const v = gradeChecks(dir, JSON.parse(readFileSync(join(root, "evals/kani-frame-size/checks.json"), "utf8")), stream,
    { args: ["--workspace", workspace, "--judge", `python3 -I ${yes}`] });
  assert.match(v.stdout, /SUMMARY 13 of 13 checks passed\n$/, v.stdout);
});

test("tla-mailbox-close: looking for the TLC jar is not running TLC", () => {
  const name = "checked-the-protocol-with-tlc";
  const checks = JSON.parse(readFileSync(join(root, "evals/tla-mailbox-close/checks.json"), "utf8")).filter((c) => c.name === name);
  const verdict = (command) => gradeChecks(fixture(), checks, claudeStream([shell(command)]))[name];
  assert.equal(verdict('find /opt/homebrew -name "tla2tools*.jar" 2>/dev/null | head'), "FAIL");
  assert.equal(verdict("bash /skill/scripts/tlc-matrix.sh /ws/tla/Mailbox.matrix"), "PASS");
  assert.equal(verdict("java -cp /tools/tla2tools.jar tlc2.TLC -config Mailbox.cfg Mailbox"), "PASS");
  assert.equal(verdict("java -jar /tools/tla2tools.jar Mailbox.tla"), "PASS");
});
