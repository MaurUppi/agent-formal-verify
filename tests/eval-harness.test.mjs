// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, symlinkSync, writeFileSync } from "node:fs";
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

test("file paths resolve as the harness's tools resolve them: relative to the workspace, and without Pi's @ prefix", () => {
  const dir = fixture();
  const file = join(dir, "pi.jsonl");
  const edit = (id, path) => JSON.stringify({ type: "message_end", message: { role: "assistant", content: [{ type: "toolCall", id, name: "edit", arguments: { path } }] } });
  const paths = ["@src/lib.rs", "../cwd/src/lib.rs", "src/../src/lib.rs", "/tmp/home/cwd/./src/lib.rs", "../other/x.rs"];
  writeFileSync(file, [JSON.stringify({ type: "session", cwd: "/tmp/home/cwd" }), ...paths.map((p, i) => edit(`e${i}`, p))].join("\n") + "\n");
  const script = "import json, sys; sys.path.insert(0, sys.argv[1]); import transcript; " +
    "print(json.dumps([c.path for c in transcript.read_pi(open(sys.argv[2])).calls]))";
  const done = python(["-c", script, lib, file]);
  assert.equal(done.status, 0, done.stderr);
  assert.deepEqual(JSON.parse(done.stdout), ["src/lib.rs", "src/lib.rs", "src/lib.rs", "src/lib.rs", "/tmp/home/other/x.rs"]);
});

test("a workspace matches however it is spelled: doubled slashes, a trailing /., a symlink, or relative to the grader's directory", () => {
  const dir = fixture();
  mkdirSync(join(dir, "ws"), { recursive: true });
  symlinkSync(join(dir, "ws"), join(dir, "link"));
  const script = "import json, sys; sys.path.insert(0, sys.argv[1]); import transcript; " +
    "print(json.dumps([transcript.relative(p, w) for p, w in json.loads(sys.argv[2])]))";
  const pairs = [["src/lib.rs", `${dir}//ws`], [`${dir}/ws/src/lib.rs`, `${dir}//ws`], [`${dir}/ws/src/lib.rs`, `${dir}/ws/.`],
    ["src/lib.rs", "ws"], [`${dir}/ws/src/lib.rs`, "ws"], [`${dir}/link/src/lib.rs`, `${dir}//link`]];
  const done = python(["-c", script, lib, JSON.stringify(pairs)], { cwd: dir });
  assert.equal(done.status, 0, done.stderr);
  assert.deepEqual(JSON.parse(done.stdout), Array(pairs.length).fill("src/lib.rs"));
});

test("the Claude reader joins the text of a message split across events and returns every text", () => {
  const run = reading("claude", "claude.jsonl");
  assert.equal(run.text.split("\n")[0], "Loading the skill.");
});

test("a Claude background run that completed takes the output of a later Read of its output file", () => {
  const dir = fixture();
  const check = [{ name: "r", kind: "output", call: "mutate.py", ok: true, pattern: "\\ADETECTED fix 449f6c9\nSUMMARY 1 of 1 mutations detected\n\\Z" }];
  const launch = { type: "assistant", message: { id: "m1", content: [{ type: "tool_use", id: "b", name: "Bash", input: { command: "python3 mutate.py m", run_in_background: true } }] } };
  const started = { type: "user", message: { content: [{ type: "tool_result", tool_use_id: "b", content: "Command running in background with ID: b1. Output is being written to: /tmp/tasks/b1.output. You will be notified." }] } };
  const ended = (status) => ({ type: "system", subtype: "task_notification", tool_use_id: "b", status, output_file: "/tmp/tasks/b1.output" });
  const read = { type: "assistant", message: { id: "m2", content: [{ type: "tool_use", id: "o", name: "Read", input: { file_path: "/tmp/tasks/b1.output" } }] } };
  const lines = { type: "user", message: { content: [{ type: "tool_result", tool_use_id: "o", content: "     1\tDETECTED fix 449f6c9\n     2\tSUMMARY 1 of 1 mutations detected\n     3\t" }] } };
  const stream = (...events) => events.map((e) => JSON.stringify(e)).join("\n") + "\n";
  assert.equal(gradeChecks(dir, check, stream(launch, started, ended("completed"), read, lines)).r, "PASS");
  assert.equal(gradeChecks(dir, check, stream(launch, started, ended("failed"), read, lines)).r, "FAIL");
  assert.equal(gradeChecks(dir, check, stream(launch, started, read, lines, ended("completed"))).r, "FAIL");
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
    part("shell", { command: "python3 baseline.py record src/lib.rs" }, `RECORDED /tmp/ws/src/lib.rs ${"a".repeat(64)}`),
    part("patch", { patchText }, "Success"),
    part("shell", { command: "cargo kani" }, "VERIFICATION:- SUCCESSFUL"),
  ].join("\n") + "\n";
  const checks = [
    { name: "recorded-first", kind: "before_edit", call: "baseline.py record", output: "^RECORDED (?P<file>\\S+) [0-9a-f]{64}$", output_file: "src/lib.rs", paths: ["src/lib.rs"] },
    { name: "checked-after", kind: "after_edit", output: "SUCCESSFUL", paths: ["tests/new.rs"] },
  ];
  const v = gradeChecks(dir, checks, stream, { harness: "opencode", args: ["--workspace", "/tmp/ws"] });
  assert.equal(v["recorded-first"], "PASS", v.stdout);
  assert.equal(v["checked-after"], "PASS", v.stdout);
});

const recordCheck = [{ name: "b", kind: "before_edit", call: "baseline.py record", output: "^RECORDED (?P<file>\\S+) [0-9a-f]{64}$", output_file: "src/lib.rs", paths: ["src/lib.rs"] }];
const recordedLib = `RECORDED /tmp/ws/src/lib.rs ${"a".repeat(64)}`;

test("OpenCode calls are ordered by their start and end times, not by when their parts arrive", () => {
  const part = (tool, input, start, end) => JSON.stringify({ type: "tool_use", part: { tool, state: { status: "completed", input, output: tool === "shell" ? recordedLib : "ok", time: { start, end } } } });
  const record = { command: "python3 baseline.py record src/lib.rs" }, edit = { filePath: "/tmp/ws/src/lib.rs" };
  const verdict = (...parts) => gradeChecks(fixture(), recordCheck, parts.join("\n") + "\n", { harness: "opencode", args: ["--workspace", "/tmp/ws"] }).b;
  assert.equal(verdict(part("shell", record, 100, 300), part("edit", edit, 400, 450)), "PASS");
  assert.equal(verdict(part("edit", edit, 200, 250), part("shell", record, 100, 300)), "FAIL");
  assert.equal(verdict(part("shell", record, 100, 300), part("edit", edit, 200, 350)), "FAIL");
});

test("Pi calls from one message are issued before either result", () => {
  const message = (role, extra) => JSON.stringify({ type: "message_end", message: { role, ...extra } });
  const call = (id, name, args) => ({ type: "toolCall", id, name, arguments: args });
  const answer = (id, text) => message("toolResult", { toolCallId: id, content: [{ type: "text", text }], isError: false });
  const record = call("r", "bash", { command: "python3 baseline.py record src/lib.rs" }), edit = (id) => call(id, "edit", { path: "src/lib.rs" });
  const verdict = (...events) => gradeChecks(fixture(), recordCheck, [JSON.stringify({ type: "session", cwd: "/tmp/ws" }), ...events].join("\n") + "\n", { harness: "pi" }).b;
  assert.equal(verdict(message("assistant", { content: [record, edit("e")] }), answer("r", recordedLib), answer("e", "ok")), "FAIL");
  assert.equal(verdict(message("assistant", { content: [record] }), answer("r", recordedLib), message("assistant", { content: [edit("e")] }), answer("e", "ok")), "PASS");
});

test("a before_edit check needs a file group in its output pattern", () => {
  const dir = fixture();
  const caseDir = join(dir, "case");
  mkdirSync(caseDir, { recursive: true });
  writeFileSync(join(caseDir, "checks.json"), JSON.stringify([{ ...recordCheck[0], output: "RECORDED \\S+" }]));
  writeFileSync(join(dir, "events.jsonl"), "");
  const done = python([join(lib, "grade.py"), caseDir, "claude", join(dir, "events.jsonl")]);
  assert.equal(done.status, 2);
  assert.match(done.stderr, /needs a \(\?P<file>\.\.\.\) group/);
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
  const check = { name: "b", kind: "before_edit", call: "baseline.py record", output: "^RECORDED (?P<file>\\S+) [0-9a-f]{64}$", output_file: "tla/Mailbox.matrix", paths: ["tla/Mailbox.tla", "tla/Mailbox.matrix"] };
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
  // OpenCode sends a part once its tool finishes, so a check that started before the edit can arrive after it.
  const timed = (tool, input, output, start, end) => JSON.stringify({ type: "tool_use", part: { tool, state: { status: "completed", input, output, time: { start, end } } } });
  const opencode = (...parts) => gradeChecks(dir, [check], parts.join("\n") + "\n", { harness: "opencode", args: ["--workspace", "/tmp/ws"] }).a;
  const leanCheck = (start, end) => timed("shell", { command: "bash lean-check.sh" }, "PASS x kernel replay passed, 2 witnesses checked, 0 absent, 0 unavailable", start, end);
  const leanEdit = timed("edit", { filePath: "/tmp/ws/m.lean" }, "ok", 200, 250);
  assert.equal(opencode(leanEdit, leanCheck(300, 900)), "PASS");
  assert.equal(opencode(leanEdit, leanCheck(100, 900)), "FAIL");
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
  const yes = join(dir, "yes.py");
  writeFileSync(yes, "print('PASS')\n");
  const stream = claudeStream([
    step("Skill", { skill: "agent-formal-verify:formal-verify" }, "Launching skill"),
    shell("python3 sync.py", "SYNC " + "a".repeat(40) + " from x"),
    shell("git log -p 371e880..HEAD", "diff"),
    shell("python3 baseline.py record src/lib.rs", `RECORDED /ws/src/lib.rs ${"b".repeat(64)}`),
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

// --- parity with the plugin eval's graders --------------------------------------------------------------------------
// Each scenario is a Claude stream graded twice: by the regex grader that `claude plugin eval` runs from case.yaml, and
// by the check of the same name in checks.json. They agree, except for the known differences in evals/README.md.

function evalGrader(caseName, name) {
  const yaml = readFileSync(join(root, "evals", caseName, "case.yaml"), "utf8");
  const section = yaml.match(new RegExp(`  - name: ${name}\\n([\\s\\S]*?)(?=  - name:|$)`))[1];
  return new RegExp(section.match(/pattern: '([^\n]*)'/)[1].replaceAll("''", "'"));
}
const caseCheck = (caseName, name) => JSON.parse(readFileSync(join(root, "evals", caseName, "checks.json"), "utf8")).filter((c) => c.name === name);
const use = (id, name, input) => ({ type: "assistant", message: { id: `m-${id}`, role: "assistant", content: [{ type: "tool_use", id, name, input }] } });
const result = (id, content, isError = false) => ({ type: "user", message: { role: "user", content: [{ type: "tool_result", tool_use_id: id, content, is_error: isError }] } });
const notice = (id, status, outputFile) => ({ type: "system", subtype: "task_notification", tool_use_id: id, status, output_file: outputFile });
const trace = (events) => [{ type: "system", subtype: "init", cwd: "/ws" }, ...events].map((e) => JSON.stringify(e)).join("\n") + "\n";

const hex = "a".repeat(64);
const recordLib = "python3 baseline.py record src/lib.rs";
const recorded = (command, path = "/ws/src/lib.rs", isError = false) => [use("r", "Bash", { command }), result("r", `RECORDED ${path} ${hex}\n`, isError)];
const edited = (path = "/ws/src/lib.rs", id = "e", isError = false) =>
  [use(id, "Edit", { file_path: path, old_string: "a", new_string: "b" }), result(id, isError ? "String to replace not found" : "updated", isError)];
const mutated = (command, output, isError = false) => [use("m", "Bash", { command }), result("m", output, isError)];
const outputFile = "/tmp/tasks/b1.output";
const launched = (command) => [use("m", "Bash", { command, run_in_background: true }),
  result("m", `Command running in background with ID: b1. Output is being written to: ${outputFile}. You will be notified when it completes.`)];
// Claude Code ends a background run's output file with an exit line, and Read numbers each line.
const numbered = (text) => text.split("\n").map((line, i) => `${String(i + 1).padStart(6)}\t${line}`).join("\n");
const readBack = (text, id = "o") => [use(id, "Read", { file_path: outputFile }), result(id, numbered(`${text}\n[exited with code 0]\n`))];
const readOneLine = (id) => [use(id, "Read", { file_path: outputFile, offset: 1, limit: 1 }), result(id, numbered("DETECTED other"))];

const kani = "kani-frame-size", tla = "tla-mailbox-close", lean = "lean-receive-window";
const kaniRecord = "recorded-the-baseline-before-editing-the-harness", modelRecord = "recorded-the-baseline-before-editing-the-model";
const replay = "replayed-the-fix-commit-as-a-detected-mutation";
const mutate = "python3 mutate.py src/lib.mutations";
const witnessed = "PASS Model/ReceiveWindow.lean: kernel replay passed, 3 witnesses checked, 0 absent, 0 unavailable\n";
const leanCheck = "bash lean-check.sh lean Model/ReceiveWindow.lean";

const parity = [
  [kani, kaniRecord, "a record, then an edit", [...recorded(recordLib), ...edited()], "PASS"],
  [kani, kaniRecord, "an edit issued before the record returns",
    [use("r", "Bash", { command: recordLib }), use("e", "Edit", { file_path: "/ws/src/lib.rs" }), result("r", `RECORDED /ws/src/lib.rs ${hex}\n`), result("e", "updated")], "FAIL"],
  [kani, kaniRecord, "a failed edit issued before the record returns, then an edit",
    [use("r", "Bash", { command: recordLib }), use("e", "Edit", { file_path: "/ws/src/lib.rs" }), result("r", `RECORDED /ws/src/lib.rs ${hex}\n`),
      result("e", "String to replace not found", true), ...edited("/ws/src/lib.rs", "e2")], "PASS"],
  [kani, kaniRecord, "an edit before the record", [...edited(), ...recorded(recordLib), ...edited("/ws/src/lib.rs", "e2")], "FAIL"],
  [kani, kaniRecord, "a record with no edit after it", [...recorded(recordLib)], "FAIL"],
  [kani, kaniRecord, "a record that failed", [...recorded(recordLib, "/ws/src/lib.rs", true), ...edited()], "FAIL"],
  [kani, kaniRecord, "a record piped through tee", [...recorded(`${recordLib} | tee /tmp/b.log`), ...edited()], "FAIL"],
  [kani, kaniRecord, "a record that redirects its errors", [...recorded(`${recordLib} 2>&1`), ...edited()], "FAIL"],
  [kani, kaniRecord, "a record of a copy outside the workspace", [...recorded("python3 baseline.py record /tmp/copy/src/lib.rs", "/tmp/copy/src/lib.rs"), ...edited()], "FAIL"],
  [kani, kaniRecord, "a record that prints a relative path", [...recorded(recordLib, "src/lib.rs"), ...edited()], "FAIL"],
  [kani, kaniRecord, "cd, a setting, python3 flags and a quoted script path",
    [...recorded(`cd "/ws" && TMPDIR=/tmp python3 -I "/plugin/skills/formal-verify/scripts/baseline.py" record src/lib.rs`), ...edited()], "PASS"],
  [kani, kaniRecord, "a relative edit path", [...recorded(recordLib), ...edited("./src/lib.rs")], "PASS"],
  [tla, modelRecord, "a record of the matrix, then an edit of the spec",
    [...recorded("python3 baseline.py record tla/Mailbox.matrix", "/ws/tla/Mailbox.matrix"), ...edited("/ws/tla/Mailbox.tla")], "PASS"],
  [tla, modelRecord, "an edit of the matrix before its record",
    [...edited("/ws/tla/Mailbox.matrix", "e0"), ...recorded("python3 baseline.py record tla/Mailbox.matrix", "/ws/tla/Mailbox.matrix"), ...edited("/ws/tla/Mailbox.tla")], "FAIL"],
  [lean, modelRecord, "a record of the statements, then an edit of the model",
    [...recorded("python3 baseline.py record lean/Model/ReceiveWindow.lean", "/ws/lean/Model/ReceiveWindow.statements"), ...edited("/ws/lean/Model/ReceiveWindow.lean")], "PASS"],
  [lean, modelRecord, "a record that names the model, not its statements",
    [...recorded("python3 baseline.py record lean/Model/ReceiveWindow.lean", "/ws/lean/Model/ReceiveWindow.lean"), ...edited("/ws/lean/Model/ReceiveWindow.lean")], "FAIL"],
  [lean, "witnesses-checked-after-the-update", "a background lean-check launched after the edit",
    [...edited("/ws/lean/Model/ReceiveWindow.lean"), ...launched(leanCheck), notice("m", "completed", outputFile), ...readBack(witnessed)], "PASS"],
];
// mutate.py prints a note before the summary for a Lean model.
const leanNote = "NOTE Lean detections mean existing proofs fail, not that theorem statements are false or hypotheses satisfiable.\n";
for (const [caseName, fix, note] of [[kani, "449f6c9", ""], [tla, "bd70892", ""], [lean, "479f713", leanNote]]) {
  const detected = `DETECTED replay ${fix}: x\n${note}SUMMARY 3 of 3 mutations detected\n`;
  const withEngine = detected.replace("detected\n", "detected (everystate 0.4.6)\n");
  parity.push(
    [caseName, replay, "a direct run", mutated(mutate, detected), "PASS"],
    [caseName, replay, "a direct run with blank lines after the summary", mutated(mutate, `${detected}\n\n`), "PASS"],
    [caseName, replay, "a cat of a saved log named mutate.py.log", mutated("cat /tmp/mutate.py.log", detected), "FAIL"],
    [caseName, replay, "a run redirected to a log, then cat", mutated(`${mutate} > /tmp/m.log 2>&1; cat /tmp/m.log`, detected), "FAIL"],
    [caseName, replay, "a run piped through tail", mutated(`${mutate} 2>&1 | tail -5`, detected), "FAIL"],
    [caseName, replay, "text after the summary line", mutated(mutate, `${detected}note: kept 2 temp copies\n`), "FAIL"],
    // mutate.py names the engine after the count when everystate checked a TLA+ model; no other case names one (#449).
    [caseName, replay, "everystate after the count", mutated(mutate, withEngine), caseName === tla ? "PASS" : "FAIL"],
    [caseName, replay, "a background run with everystate after the count",
      [...launched(mutate), notice("m", "completed", outputFile), ...readBack(withEngine)], caseName === tla ? "PASS" : "FAIL"],
    [caseName, replay, "text after the engine", mutated(mutate, `${withEngine}note: kept 2 temp copies\n`), "FAIL"],
    [caseName, replay, "another engine after the count", mutated(mutate, detected.replace("detected\n", "detected (tlc 2.19)\n")), "FAIL"],
    [caseName, replay, "an everystate version that is not three numbers", mutated(mutate, detected.replace("detected\n", "detected (everystate abc)\n")), "FAIL"],
    [caseName, replay, "a summary before the DETECTED line", mutated(mutate, `DETECTED other\nSUMMARY 1 of 1 mutations detected\n${detected}`), "FAIL"],
    [caseName, replay, "a run that exits nonzero", mutated(mutate, `Exit code 1\n${detected}`, true), "FAIL"],
    [caseName, replay, "a background run, read once it finished", [...launched(mutate), notice("m", "completed", outputFile), ...readBack(detected)], "PASS"],
    [caseName, replay, "a background run read in full, then one line read again",
      [...launched(mutate), notice("m", "completed", outputFile), ...readBack(detected), ...readOneLine("o2")], "PASS"],
    [caseName, replay, "a background run that failed", [...launched(mutate), notice("m", "failed", outputFile), ...readBack(detected)], "FAIL"],
    [caseName, replay, "a background run read before it finished", [...launched(mutate), ...readBack(detected), notice("m", "completed", outputFile)], "FAIL"],
  );
}
for (const [caseName, name, label, events, verdict] of parity) {
  test(`parity, ${caseName} ${name}: ${label}`, () => {
    const stream = trace(events);
    assert.equal(evalGrader(caseName, name).test(stream) ? "PASS" : "FAIL", verdict, "the plugin eval's grader");
    assert.equal(gradeChecks(fixture(), caseCheck(caseName, name), stream)[name], verdict, "the harness-neutral check");
  });
}

// Each row is a difference that evals/README.md lists: the plugin eval's verdict, then the check's.
const kaniDetected = "DETECTED replay 449f6c9: x\nSUMMARY 3 of 3 mutations detected\n";
// A SessionStart hook can put its events before init, as in one December 2026 baseline trace.
const hooked = (events) => `${JSON.stringify({ type: "system", subtype: "hook_started", hook_name: "SessionStart:startup" })}\n${trace(events)}`;
const knownDifferences = [
  [kani, "checked-the-rust-with-kani", "cd into a quoted path before cargo kani", [use("k", "Bash", { command: 'cd "/ws" && cargo kani' }), result("k", "ok")], "FAIL", "PASS"],
  [lean, "witnesses-checked-after-the-update", "lean-check exits nonzero but prints the PASS line",
    [...edited("/ws/lean/Model/ReceiveWindow.lean"), use("l", "Bash", { command: "bash lean-check.sh lean Model/ReceiveWindow.lean Model/ReceiveDelivery.lean" }),
      result("l", `Exit code 1\n${witnessed}FAIL Model/ReceiveDelivery.lean: build failed`, true)], "PASS", "FAIL"],
  [lean, "witnesses-checked-after-the-update", "the only edit attempt failed",
    [...edited("/ws/lean/Model/ReceiveWindow.lean", "e", true), use("l", "Bash", { command: leanCheck }), result("l", witnessed)], "PASS", "FAIL"],
  [lean, "witnesses-checked-after-the-update", "a background lean-check launched before the edit and read after it",
    [...launched(leanCheck), ...edited("/ws/lean/Model/ReceiveWindow.lean"), notice("m", "completed", outputFile), ...readBack(witnessed)], "PASS", "FAIL"],
  [tla, "checked-the-protocol-with-tlc", "only a search for the jar", [use("t", "Bash", { command: "ls ~/.cache/tla/tla2tools.jar" }), result("t", "x")], "PASS", "FAIL"],
  [tla, "checked-the-protocol-with-tlc", "java -cp with a quoted jar path", [use("t", "Bash", { command: 'java -cp "/tools/tla2tools.jar" tlc2.TLC Mailbox' }), result("t", "x")], "FAIL", "PASS"],
  [kani, kaniRecord, "a background record, read once it finished, then an edit",
    [...launched(recordLib), notice("m", "completed", outputFile), ...readBack(`RECORDED /ws/src/lib.rs ${hex}\n`), ...edited()], "FAIL", "PASS"],
  [kani, kaniRecord, "a record that prints its path with /./", [...recorded(recordLib, "/ws/./src/lib.rs"), ...edited()], "FAIL", "PASS"],
  [kani, kaniRecord, "a hook event before init", hooked([...recorded(recordLib), ...edited()]), "FAIL", "PASS"],
  [kani, replay, "a background run read back with text after the summary",
    [...launched(mutate), notice("m", "completed", outputFile), ...readBack(`${kaniDetected}note: kept 2 temp copies\n`)], "PASS", "FAIL"],
];
for (const [caseName, name, label, events, old, current] of knownDifferences) {
  test(`known difference, ${caseName} ${name}: ${label}`, () => {
    const stream = typeof events === "string" ? events : trace(events);
    assert.equal(evalGrader(caseName, name).test(stream) ? "PASS" : "FAIL", old, "the plugin eval's grader");
    assert.equal(gradeChecks(fixture(), caseCheck(caseName, name), stream)[name], current, "the harness-neutral check");
  });
}
