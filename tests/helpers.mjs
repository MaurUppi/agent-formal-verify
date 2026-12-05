// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

// Every test file imports this module, so each helper a test starts sees its own settings at their defaults
// unless the test sets them, whatever the developer's shell exports.
delete process.env.TLC_ENGINE;
delete process.env.EVERYSTATE;
delete process.env.TLC_TIMEOUT;
delete process.env.TLC_WORKERS;
delete process.env.TLC_CACHE;
delete process.env.TLC_HTML_REPORT;
delete process.env.KANI_HARNESS_TIMEOUT;
delete process.env.FORMAL_MIN_FREE_GIB;

export const root = fileURLToPath(new URL("..", import.meta.url));
export const scripts = join(root, "skills/formal-verify/scripts");
export const logs = join(root, "tests/fixtures");
export const includes = (text, part) => assert.ok(text.includes(part), `${JSON.stringify(text)} lacks ${JSON.stringify(part)}`);
export const excludes = (text, part) => assert.ok(!text.includes(part), `${JSON.stringify(text)} has ${JSON.stringify(part)}`);

// Write " in <t>s" for the " in 0.1s" that the matrix runner puts on a run's line, so two outputs compare equal when only
// the times differ, and still differ when one has a time and the other none.
export const untimed = (text) => text.replace(/ in \d+\.\ds(?=[:\n])/g, " in <t>s");

// Keep the checker's stdout separate while its stderr reader exits after the first progress line.
export function disconnectProgress(script, options) {
  const pipeline = 'exec 3>&1; python3 -B - 2>&1 >&3 3>&- | head -n 1 >&2; exit "${PIPESTATUS[0]}"';
  return spawnSync("bash", ["-c", pipeline], { ...options, input: script });
}

const fixtures = [];
export function removeFixtures() {
  for (const dir of fixtures.splice(0)) rmSync(dir, { recursive: true, force: true });
}
// Leave a fixture in place after the test, for a failure that needs its files to diagnose.
export function keepFixture(dir) {
  fixtures.splice(fixtures.indexOf(dir) >>> 0, 1);
}
export function fixture() {
  const dir = mkdtempSync(join(tmpdir(), "formal-tools-"));
  fixtures.push(dir);
  mkdirSync(join(dir, "bin"));
  return dir;
}
export function command(dir, name, body) {
  const path = join(dir, "bin", name);
  writeFileSync(path, "#!/bin/bash\n" + body + "\n");
  chmodSync(path, 0o755);
  return path;
}
export const KANI = "0.68.0";
export const TOOLCHAIN = "nightly-2026-08-21-aarch64-apple-darwin";
export const bundle = (dir) => join(dir, `kani/kani-${KANI}`);
export const python = spawnSync("python3", ["-c", "import sys; print(sys.executable)"], { encoding: "utf8" }).stdout.trim();
export const writeJson = (path, value) => writeFileSync(path, JSON.stringify(value));
// Behaves as the pinned kani-driver, configured by driver.json and report.json in the fixture directory.
export const DRIVER = readFileSync(join(logs, "kani-driver.py"), "utf8");
// Install a fake Kani bundle at dir/kani, for KANI_HOME, that driver.json in dir configures.
export function installKani(dir, config = {}) {
  for (const path of ["bin/kani-compiler", "bin/cbmc", "toolchain/bin/rustc", "toolchain/bin/cargo"]) {
    const file = join(bundle(dir), path);
    mkdirSync(join(file, ".."), { recursive: true });
    writeFileSync(file, "#!/bin/sh\nexit 0\n");
    chmodSync(file, 0o755);
  }
  for (const executable of ["bin/kani-driver", "toolchain/bin/cargo"]) {
    const path = join(bundle(dir), executable);
    writeFileSync(path, `#!${python}\n${DRIVER}`);
    chmodSync(path, 0o755);
  }
  writeFileSync(join(bundle(dir), "rust-toolchain-version"), `${TOOLCHAIN}\n`);
  writeJson(join(dir, "driver.json"), { version: KANI, harnesses: {}, ...config });
  return dir;
}
const completed = 'echo "Model checking completed. No error has been found."';
// One entry of TLC's coverage statistics as its -tool output sends it, under the code of a next-state step (2772) or of
// the initial predicate (2773): a name, its place, and the distinct states and the states it generated.
export const entry = (name, place, generated, code = 2772) => `@!@!@STARTMSG ${code}:0 @!@!@\n<${name} ${place}>: ${generated}:${generated}`;
export const covered = (name, generated, line = 1) => entry(name, `line ${line}, col 1 to line ${line}, col 4 of module One`, generated);
// The matrix runner lists a passing spec's actions and explores it again to see which fire. The fakes answer both
// with `explore`, apart from the body, which then sees only the matrix's own runs and reach checks.
// Action is TLC's own name for a step no operator surrounds, so the default needs no module that defines it.
export function fakeTlc(dir, body, explore = `echo "${covered("Action", 1)}"; ${completed}`) {
  return command(dir, "tlc-java", [
    'if [[ "$*" == *"-help"* ]]; then',
    '  echo "TLC - provides model checking and simulation of TLA+ specifications - Version 2.19 of 08 August 2024"',
    '  exit 0',
    'fi',
    '[ "$1" = "-version" ] && exit 0',
    'if [[ "$*" == *" -coverage "* ]]; then',
    'cfg=$(printf "%s\\n" "$@" | grep "MC.cfg$")',
    explore,
    'exit 0',
    'fi',
    body,
  ].join("\n"));
}
// What everystate gives: for a listing, the actions its postcondition prints, each at column 1 of module One unless
// it names another, and for an exploration, a dump with one edge per fired label. The releases print the listing on one
// line; with wrapped, it is laid out as everystate's main branch prints it, which is TLC's way, a value to a line.
export const explored = (listed, labels, { wrapped = false } = {}) => {
  const [open, between, close] = wrapped ? ["<< ", ",\n        ", " >>"] : ["<<", ", ", ">>"];
  const tuple = ([name, line, module = "One"]) => `${open}${[`\\"${name}\\"`, line, 1, `\\"${module}\\"`].join(between)}${close}`;
  const set = wrapped ? `{ ${listed.map(tuple).join(",\n     ")} }` : `{${listed.map(tuple).join(", ")}}`;
  return [
    'graph=$(printf "%s\\n" "$@" | grep "graph.dot$")',
    'token=$(sed -n "s/^POSTCONDITION Listed//p" "$cfg")',
    wrapped ? `echo "<< \\"$token\\",\n   ${set} >>"` : `echo "<<\\"$token\\", ${set}>>"`,
    ...labels.map((label) => `[ -z "$graph" ] || printf '%s\\n' '1 -> 2 [label="${label}",color="black",fontcolor="black"];' >> "$graph"`),
    completed,
  ].join("\n");
};
export function fakeEverystate(dir, body, version = "0.4.6", explore = explored([["Step", 1]], ["Step"])) {
  return command(dir, "everystate", [
    `[ "$1" = "--version" ] && { echo "everystate ${version}"; exit 0; }`,
    'cfg=$(printf "%s\\n" "$@" | grep "MC.cfg$")',
    'if [[ "$*" == *" -dump "* ]] || grep -q "^POSTCONDITION Listed" "$cfg" 2>/dev/null; then',
    explore,
    'exit 0',
    'fi',
    body,
  ].join("\n"));
}
export const leanPin = "leanprover/lean4:v4.34.1";
// A fake elan line that lists the pin as installed, as the Lean checker asks before any elan run.
export const elanListsPin = `[ "$1 $2" = "toolchain list" ] && { echo "${leanPin} (default)"; exit 0; }`;
export function writeLeanProject(project) {
  mkdirSync(project, { recursive: true });
  writeFileSync(join(project, "lakefile.toml"), 'name = "model"\n');
  writeFileSync(join(project, "lean-toolchain"), leanPin + "\n");
}
export function run(dir, script, args = [], extra = {}) {
  return spawnSync(script.endsWith(".py") ? "python3" : "bash", [join(scripts, script), ...args], {
    encoding: "utf8",
    env: {
      ...process.env,
      PATH: join(dir, "bin") + ":" + process.env.PATH,
      JAVA: command(dir, "java", "exit 0"),
      TLC_JAR: "",
      TASK_TRACE: join(dir, "calls"),
      ...extra,
    },
  });
}

function isGone(pid) {
  try {
    process.kill(pid, 0);
    return false;
  } catch (error) {
    return error.code === "ESRCH";
  }
}

export function isStopped(pid) {
  if (isGone(pid)) return true;
  try {
    const stat = readFileSync(`/proc/${pid}/stat`, "utf8");
    const afterName = stat.slice(stat.lastIndexOf(") ") + 2);
    if (afterName.startsWith("Z")) return true;
  } catch {
    // Non-Linux hosts have no /proc/<pid>/stat; fall back to ps below.
  }
  const ps = spawnSync("ps", ["-o", "stat=", "-p", String(pid)], { encoding: "utf8" });
  if (!ps.error && ps.status === 0 && (ps.stdout.trim() === "" || ps.stdout.trim().startsWith("Z"))) return true;
  // The parent can reap a zombie during the checks above, and ps then lists nothing and exits 1.
  return isGone(pid);
}

export function processesWhere(match) {
  const listing = spawnSync("ps", ["-A", "-ww", "-o", "pid=,command="], { encoding: "utf8" }).stdout;
  return listing.split("\n").map((line) => line.trim().split(/\s+/)).filter(([pid, ...command]) => pid && match(command.join(" "))).map(([pid]) => Number(pid));
}

export function waitFor(condition) {
  const deadline = Date.now() + 1000;
  while (!condition() && Date.now() < deadline) {
    Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 25);
  }
  return condition();
}

export function assertProcessStopped(pid) {
  const deadline = Date.now() + 1000;
  while (!isStopped(pid) && Date.now() < deadline) {
    Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 25);
  }
  assert.ok(isStopped(pid), `expected child process ${pid} to stop`);
}
