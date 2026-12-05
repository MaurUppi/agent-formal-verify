// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { chmodSync, existsSync, mkdirSync, readdirSync, readFileSync, realpathSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { afterEach, test } from "node:test";
import { fixture, removeFixtures, root } from "./helpers.mjs";

afterEach(removeFixtures);
const lib = join(root, "evals/lib");
const harnessFixtures = join(root, "tests/fixtures/harness");
const python = (args, options = {}) => spawnSync("python3", ["-I", ...args], { encoding: "utf8", ...options });

// --- the runner ----------------------------------------------------------------------------------------------------

const fakeCase = (prompt, timeout) => `schema_version: "1.1"
name: fake
execution:
  max_turns: 5
  timeout_seconds: ${timeout}
  allowed_tools: [Read]
  prompt: |
    ${prompt}
    Second line.
context:
  scaffold_script: scaffold.sh
graders:
  - name: loaded
    type: tool_used
`;

function fakeRoot() {
  const dir = fixture();
  for (const name of ["fake", "slow"]) {
    const caseDir = join(dir, "repo/evals", name);
    mkdirSync(caseDir, { recursive: true });
    writeFileSync(join(caseDir, "case.yaml"), fakeCase(name === "slow" ? "HANG please" : "Do the work.", name === "slow" ? 1 : 60));
    writeFileSync(join(caseDir, "scaffold.sh"), "#!/bin/bash\nset -euo pipefail\necho alpha > notes.txt\npwd > scaffold-cwd.txt\necho \"$HOME\" > scaffold-home.txt\ncompgen -e | sort > scaffold-env-names.txt\n");
    writeFileSync(join(caseDir, "checks.json"), JSON.stringify([
      { name: "loaded-setup", kind: "skill", skill: "setup" },
      { name: "said-it", kind: "reply", pattern: "^The setup skill prepares" },
      { name: "edited-notes", kind: "file", path: "notes.txt", pattern: "beta" },
      { name: "judged", kind: "judge", criteria: "x", focus: "reply" },
    ]));
  }
  writeFileSync(join(dir, "repo/package.json"), JSON.stringify({ name: "fake", files: ["opencode.mjs", "skills/", "!skills/**/.lake/", "README.md"] }));
  writeFileSync(join(dir, "repo/opencode.mjs"), "export default {};\n");
  writeFileSync(join(dir, "repo/README.md"), "readme\n");
  for (const skill of ["setup", "formal-verify"]) mkdirSync(join(dir, "repo/skills", skill, ".lake"), { recursive: true });
  writeFileSync(join(dir, "repo/skills/setup/SKILL.md"), "setup\n");
  writeFileSync(join(dir, "repo/skills/setup/.lake/big"), "x");
  // The fake agents record their arguments, environment and whether stdin is /dev/null, then play a canned session.
  // On HANG they wait on a child that adds a line to ticks.txt every 0.1 s, so a timeout that kills only the agent
  // leaves the file growing.
  for (const [name, canned] of [["opencode", "opencode.jsonl"], ["pi", "pi.jsonl"]]) {
    const body = `case "$*" in *HANG*) while :; do echo tick >> ticks.txt; sleep 0.1; done & echo $! > child.pid; wait;; esac
python3 -I -c 'import os; print(os.path.samestat(os.fstat(0), os.stat(os.devnull)))' > stdin-is-devnull.txt
printf '%s\\n' "$@" > argv.txt
env | grep -E '^(HOME|XDG_|OPENCODE_)' | sort > env.txt
compgen -e | sort > env-names.txt
echo beta > notes.txt
cat ${join(harnessFixtures, canned)}
`;
    const path = join(dir, "bin", name);
    writeFileSync(path, "#!/bin/bash\n" + body);
    chmodSync(path, 0o755);
  }
  return dir;
}

function runner(dir, args, extra = {}) {
  return python([join(lib, "run.py"), "--root", join(dir, "repo"), "--real-home", join(dir, "real"), "--out", join(dir, "out"), ...args], {
    env: { ...process.env, ...extra, PATH: `${join(dir, "bin")}:${process.env.PATH}` }, timeout: 60000,
  });
}
const runDir = (done) => done.stdout.match(/^RUN (.+)$/m)[1];

test("run.py runs a case on OpenCode with a staged home, a plugin copy and no stdin", () => {
  const dir = fakeRoot();
  const done = runner(dir, ["--harness", "opencode", "--model", "prov/m", "--case", "fake"]);
  assert.equal(done.status, 0, done.stderr);
  const run = runDir(done);
  assert.match(done.stdout, /^PASS loaded-setup$/m);
  assert.match(done.stdout, /^PASS said-it$/m);
  assert.match(done.stdout, /^PASS edited-notes$/m);
  assert.match(done.stdout, /^SKIP judged: no judge given$/m);
  assert.match(done.stdout, /^SUMMARY 3 of 4 checks passed, 1 skipped$/m);
  const workspace = join(run, "home/cwd");
  assert.equal(readFileSync(join(workspace, "stdin-is-devnull.txt"), "utf8").trim(), "True");
  assert.equal(readFileSync(join(workspace, "scaffold-home.txt"), "utf8").trim(), join(run, "home"));
  assert.equal(readFileSync(join(workspace, "scaffold-cwd.txt"), "utf8").trim(), realpathSync(workspace));
  assert.deepEqual(readdirSync(join(run, "home/plugin")).sort(), ["README.md", "opencode.mjs", "package.json", "skills"]);
  assert.ok(existsSync(join(run, "home/plugin/skills/setup/SKILL.md")));
  assert.ok(!existsSync(join(run, "home/plugin/skills/setup/.lake")));
  const argv = readFileSync(join(workspace, "argv.txt"), "utf8").split("\n");
  assert.deepEqual(argv.slice(0, 8), ["run", "--standalone", "--format", "json", "--auto", "--model", "prov/m", "Do the work."]);
  assert.equal(argv[8], "Second line.");
  const env = readFileSync(join(workspace, "env.txt"), "utf8");
  assert.match(env, new RegExp(`^HOME=${join(run, "home")}$`, "m"));
  assert.match(env, new RegExp(`^XDG_CONFIG_HOME=${join(run, "home/.config")}$`, "m"));
  for (const [variable, sub] of [["XDG_DATA_HOME", ".local/share"], ["XDG_CACHE_HOME", ".cache"], ["XDG_STATE_HOME", ".local/state"]]) {
    assert.match(env, new RegExp(`^${variable}=${join(dir, "real", sub)}$`, "m"));
  }
  assert.match(env, /^OPENCODE_DISABLE_CLAUDE_CODE=1$/m);
  const config = JSON.parse(env.match(/^OPENCODE_CONFIG_CONTENT=(.*)$/m)[1]);
  assert.deepEqual(config, { plugin: [`file://${join(run, "home/plugin")}`], permission: { question: "deny", subagent: "deny", execute: "deny" } });
  assert.equal(JSON.parse(readFileSync(join(run, "grades.json"), "utf8")).harness, "opencode");
  assert.ok(existsSync(join(run, "events.jsonl")) && existsSync(join(run, "stderr.txt")));
});

test("run.py runs a case on Pi with the real agent dir and the two skills", () => {
  const dir = fakeRoot();
  const done = runner(dir, ["--harness", "pi", "--model", "prov/m", "--case", "fake"]);
  assert.equal(done.status, 0, done.stderr);
  const run = runDir(done);
  assert.match(done.stdout, /^SUMMARY 3 of 4 checks passed, 1 skipped$/m);
  const argv = readFileSync(join(run, "home/cwd/argv.txt"), "utf8").split("\n");
  const plugin = join(run, "home/plugin");
  assert.deepEqual(argv.slice(0, -1), ["-p", "--mode", "json", "--model", "prov/m", "--agent-dir", join(dir, "real/.pi/agent"), "--no-session",
    "--no-context-files", "--no-skills", "--no-extensions", "--no-prompt-templates", "--no-themes", "--no-mcp",
    "--skill", join(plugin, "skills/formal-verify"), "--skill", join(plugin, "skills/setup"), "Do the work.\nSecond line."].flatMap((a) => a.split("\n")));
});

test("run.py refuses to run Pi when its agent dir would change the system prompt", () => {
  for (const name of ["SYSTEM.md", "APPEND_SYSTEM.md"]) {
    const dir = fakeRoot();
    mkdirSync(join(dir, "real/.pi/agent"), { recursive: true });
    writeFileSync(join(dir, "real/.pi/agent", name), "Always answer in French.\n");
    const done = runner(dir, ["--harness", "pi", "--model", "prov/m", "--case", "fake"]);
    assert.equal(done.status, 2, name);
    assert.ok(done.stderr.includes(`Pi would add ${join(dir, "real/.pi/agent", name)} to every run's system prompt`), done.stderr);
    assert.doesNotMatch(done.stdout, /^RUN /m, name);
    assert.equal(runner(dir, ["--harness", "opencode", "--model", "prov/m", "--case", "fake"]).status, 0, name);
  }
});

// The agent runs with its tools approved and no sandbox, so a token exported in the caller's shell must not reach it.
const passedNames = new Set(["HOME", "PATH", "TMPDIR", "USER", "LOGNAME", "SHELL", "LANG", "TERM", "NODE_USE_SYSTEM_CA",
  "PI_OFFLINE", "PI_SKIP_VERSION_CHECK", "PI_TELEMETRY", "XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_CACHE_HOME", "XDG_STATE_HOME",
  "OPENCODE_DISABLE_CLAUDE_CODE", "OPENCODE_CONFIG_CONTENT", "PWD", "SHLVL", "OLDPWD"]);

test("run.py gives the scaffold and the agent none of the caller's other variables", () => {
  for (const harness of ["opencode", "pi"]) {
    const dir = fakeRoot();
    const done = runner(dir, ["--harness", harness, "--model", "prov/m", "--case", "fake"], { AFV_CALLER_ONLY: "must-not-pass" });
    assert.equal(done.status, 0, done.stderr);
    for (const file of ["scaffold-env-names.txt", "env-names.txt"]) {
      const names = readFileSync(join(runDir(done), "home/cwd", file), "utf8").split("\n").filter(Boolean);
      assert.ok(names.includes("HOME") && names.includes("PATH"), `${harness} ${file}`);
      assert.deepEqual(names.filter((name) => !passedNames.has(name)), [], `${harness} ${file}`);
    }
  }
});

test("run.py kills an agent that outlives the case's timeout, still grades, and exits 1", () => {
  const dir = fakeRoot();
  const done = runner(dir, ["--harness", "pi", "--model", "prov/m", "--case", "slow"]);
  assert.equal(done.status, 1);
  assert.match(done.stderr, /PROBLEM slow: timed out after 1 seconds/);
  assert.match(done.stdout, /^SUMMARY /m);
  // A killed child can stay a zombie where nothing reaps it, as under a container's PID 1, so watch what it does.
  const workspace = join(runDir(done), "home/cwd");
  const ticks = () => readFileSync(join(workspace, "ticks.txt"), "utf8").length;
  const before = ticks();
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 600);
  const survived = ticks() > before;
  if (survived) process.kill(Number(readFileSync(join(workspace, "child.pid"), "utf8")), "SIGKILL");
  assert.ok(before > 0, "the child never ran");
  assert.ok(!survived, "the agent's child outlived the timeout");
});

test("run.py rejects an unknown case and a missing model with status 2", () => {
  const dir = fakeRoot();
  assert.equal(runner(dir, ["--harness", "pi", "--model", "m", "--case", "nonesuch"]).status, 2);
  assert.equal(runner(dir, ["--harness", "pi"]).status, 2);
  assert.equal(runner(dir, ["--harness", "claude", "--model", "m"]).status, 2);
});

test("run.py runs every case --runs times, each in its own directory", () => {
  const dir = fakeRoot();
  const done = runner(dir, ["--harness", "opencode", "--model", "prov/m", "--case", "fake", "--runs", "2"]);
  assert.equal(done.status, 0, done.stderr);
  assert.equal(new Set(done.stdout.match(/^RUN .+$/gm)).size, 2);
});
