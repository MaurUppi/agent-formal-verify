// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { afterEach, test } from "node:test";
import { covered, entry, excludes, explored, fakeEverystate, fakeTlc, fixture, includes, removeFixtures, run, untimed } from "./helpers.mjs";

afterEach(removeFixtures);

const completed = 'echo "Model checking completed. No error has been found."';
const constantN = 'n=$(sed -n "s/^  N = //p" "$(printf "%s\\n" "$@" | grep "MC.cfg$")")';
// A run passes with ten states for each unit of N, so the runs of a matrix differ in size.
const sized = `${constantN}\n${completed}\necho "$((n * 10)) distinct states found"`;
// Records each call's N, as "list N" when it only lists the actions and as "N" when it explores.
const traced = 'n=$(sed -n "s/^  N = //p" "$cfg"); grep -q "^CONSTRAINT NoStates" "$cfg" && n="list $n"; echo "$n" >> "$TASK_TRACE"';
// Fake TLC coverage that depends on the run's N: each action as [name, generated, line].
const coverageByN = (cases) => [
  traced,
  'case "$(sed -n "s/^  N = //p" "$cfg")" in',
  ...Object.entries(cases).map(([n, actions]) => `${n}) ${actions.map((action) => `echo "${covered(...action)}"`).join("; ")};;`),
  "esac",
  completed,
].join("\n");

// The fake TLC puts each action at column 1 of a line, so the module names it there, as the runner checks.
const definitions = { 2: "Init", 3: "Next", 5: "Step", 6: "CrashOne", 8: "Reset" };
const source = Array.from({ length: 9 }, (_, index) => (definitions[index + 1] ? `${definitions[index + 1]} == TRUE` : "")).join("\n");

function model(lines, module = source) {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), `${module}\n`);
  writeFileSync(join(dir, "One.matrix"), lines.join("\n") + "\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  return dir;
}
const tlc = (dir, explore, { args = [], body = sized, env = {} } = {}) =>
  run(dir, "tlc-matrix.sh", [join(dir, "One.matrix"), ...args], { JAVA: fakeTlc(dir, body, explore), TLC_JAR: join(dir, "tools.jar"), ...env });
const everystate = (dir, explore, body = sized) =>
  run(dir, "tlc-matrix.sh", [join(dir, "One.matrix")], {
    TLC_ENGINE: "everystate", EVERYSTATE: fakeEverystate(dir, body, "0.4.6", explore), JAVA: join(dir, "no-such-java"),
  });

const twoRuns = ["spec One.tla", "run n=1 | N=1", "run n=2 | N=2"];
const resetNeverFires = coverageByN({
  1: [["Init", 1, 2], ["Step", 3, 5], ["Reset", 0, 8]],
  2: [["Init", 1, 2], ["Step", 9, 5], ["Reset", 0, 8]],
});

test("an action that no run fires fails the matrix, and an unfired line exempts it", () => {
  const failed = tlc(model(twoRuns), resetNeverFires);
  assert.equal(failed.status, 1, failed.stdout);
  assert.equal(untimed(failed.stdout), "ENGINE TLC 2.19 (custom JAR)\nPASS One n=1 10 distinct states found in <t>s\nPASS One n=2 20 distinct states found in <t>s\n"
    + "FAIL One action Reset: never fired in any run (line 8)\nSUMMARY 2 of 2 runs passed, 30 distinct states in total, 1 action never fired\n");

  const exempt = tlc(model([...twoRuns, "unfired Reset"]), resetNeverFires);
  assert.equal(exempt.status, 0, exempt.stdout);
  includes(exempt.stdout, "PASS One actions: every action TLC lists fired in some run; unfired exempts Reset\nSUMMARY 2 of 2 runs passed, 30 distinct states in total\n");
});

test("an action that any run fires passes, exploring the smallest runs first until all have fired", () => {
  const dir = model(["spec One.tla", "run big | N=9", "run middle | N=5", "run small | N=1"]);
  const result = tlc(dir, coverageByN({
    1: [["Step", 3, 5], ["Reset", 0, 8]], 5: [["Step", 3, 5], ["Reset", 2, 8]], 9: [["Step", 3, 5], ["Reset", 2, 8]],
  }));
  assert.equal(result.status, 0, result.stdout);
  includes(result.stdout, "PASS One actions: every action TLC lists fired in some run\n");
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "list 1\nlist 5\nlist 9\n1\n5\n");
});

test("an action that only a bigger run lists is still judged", () => {
  // TLC lists no step for a quantifier over an empty set, so the small run alone does not know of CrashOne.
  const result = tlc(model(twoRuns), coverageByN({ 1: [["Step", 3, 5]], 2: [["Step", 3, 5], ["CrashOne", 0, 6]] }));
  assert.equal(result.status, 1, result.stdout);
  includes(result.stdout, "FAIL One action CrashOne: never fired in any run (line 6)\n");
});

test("listing and exploring keep a run's constants and symmetry and drop its checks and deadlock check", () => {
  const dir = model(["spec One.tla", "symmetry Perms", "check INVARIANTS Small", "run n=1 | N=1"]);
  const result = tlc(dir, `cat "$cfg" >> "$TASK_TRACE"\necho "${covered("Step", 1, 5)}"\n${completed}`);
  assert.equal(result.status, 0, result.stdout);
  const base = "CONSTANTS\n  N = 1\nSPECIFICATION Spec\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
  const [listing, exploration] = readFileSync(join(dir, "calls"), "utf8").split(/(?<=NoStates[A-Za-z0-9]+\n)/);
  assert.match(listing.slice(base.length), /^CONSTRAINT NoStatesActions[a-f0-9]+\n$/);
  assert.deepEqual([listing.slice(0, base.length), exploration], [base, base]);
});

test("a filtered run, a failed run or a malformed line gives no verdict on actions", () => {
  const failsAtTwo = `${constantN}\n[ "$n" = 2 ] && { echo "Error: Invariant Small is violated."; exit 12; }\n${completed}`;
  for (const [lines, options] of [
    [twoRuns, { args: ["n=1"] }],
    [twoRuns, { body: failsAtTwo }],
    [["spec One.tla", "run n=1 | N=1", "run n=2"], {}],
  ]) {
    const dir = model(lines);
    const result = tlc(dir, resetNeverFires, options);
    excludes(result.stdout, " action");
    assert.equal(existsSync(join(dir, "calls")), false, result.stdout);
  }
});

test("an exploration that lists no action is noted, and one that fails fails the matrix", () => {
  const none = tlc(model(["spec One.tla", "run n=1 | N=1"]), completed);
  assert.equal(none.status, 0, none.stdout);
  includes(none.stdout, "NOTE One actions: not checked, TLC listed none\n");

  // The listing asks for -tool output, which marks an error by its message code and not by an "Error:" prefix.
  const broken = tlc(model(["spec One.tla", "run n=1 | N=1"]), 'echo "@!@!@STARTMSG 1000:1 @!@!@"; echo "out of memory"; exit 255');
  assert.equal(broken.status, 1, broken.stdout);
  includes(broken.stdout, "FAIL One actions: not collected in run 'n=1': Error: out of memory\n");
});

// A coverage entry at any place, with its generated states.
const at = (name, place, generated, code) => `echo "${entry(name, place, generated, code)}"`;
const oneRun = ["spec One.tla", "run n=1 | N=1"];

test("TLC does not judge the conjuncts of the initial predicate", () => {
  // TLC gives each conjunct its own entry, and counts the states under the one that completes them.
  const conjunct = at("Action", "line 8, col 9 to line 8, col 13 of module One", 0, 2773);
  const result = tlc(model(oneRun), [conjunct, `echo "${covered("Step", 2, 5)}"`, completed].join("\n"));
  assert.equal(result.status, 0, result.stdout);
  includes(result.stdout, "PASS One actions: every action TLC lists fired in some run\n");
});

test("TLC judges two steps of one name by their places", () => {
  const next = (line, generated) => at("Next", `line 3, col 1 to line 3, col 4 of module One (${line} 12 ${line} 31)`, generated);
  const result = tlc(model(oneRun), [next(5, 3), next(7, 0), completed].join("\n"));
  assert.equal(result.status, 1, result.stdout);
  includes(result.stdout, "FAIL One action Next: never fired in any run (line 7)\n");
});

test("TLC judges a step written in Spec apart from the others there", () => {
  const unnamed = (column, generated) => at("Action", `line 8, col ${column} to line 8, col ${column + 4} of module One`, generated);
  const result = tlc(model(oneRun), [unnamed(9, 1), unnamed(22, 0), completed].join("\n"));
  assert.equal(result.status, 1, result.stdout);
  includes(result.stdout, "FAIL One action Action: never fired in any run (line 8)\n");
});

test("TLC counts the steps of an INSTANCE as one, so the runner does not pass them", () => {
  const module = "I == INSTANCE Inner\nLOCAL INSTANCE Inner\n\tINSTANCE Inner";
  const place = (line, from, to) => `line ${line}, col ${from} to line ${line}, col ${to} of module One`;
  for (const [name, where, line] of [
    ["I!Step", place(1, 1, 1), 1],
    ["Step", place(2, 7, 20), 2],
    ["Step", place(3, 9, 22), 3],
    ["Step", "line 4, col 1 to line 4, col 14 of module Base", 4],
    // Steps written in an instanced Spec carry TLC's placeholder name, filed at the INSTANCE statement too.
    ["Action", place(1, 1, 19), 1],
    ["Action", place(2, 7, 20), 2],
  ]) {
    const result = tlc(model(oneRun, module), [at(name, where, 2), completed].join("\n"));
    assert.equal(result.status, 0, result.stdout);
    const of = where.endsWith("Base") ? " of Base" : "";
    includes(result.stdout, `NOTE One actions: not decided for the steps that TLC counts together as ${name} (line ${line}${of}), `
      + "as it does all that an INSTANCE brings in; use TLC_ENGINE=everystate\n");
    excludes(result.stdout, "PASS One actions");
  }

  const dead = tlc(model(oneRun, module), [at("I!Step", place(1, 1, 1), 0), completed].join("\n"));
  assert.equal(dead.status, 1, dead.stdout);
  includes(dead.stdout, "FAIL One action I!Step: never fired in any run (line 1)\n");
});

test("a definition after a tab is its own step, as TLC counts the tab to column 9", () => {
  const step = at("Step", "line 1, col 9 to line 1, col 12 of module One", 2);
  const result = tlc(model(oneRun, "\tStep == TRUE"), [step, completed].join("\n"));
  assert.equal(result.status, 0, result.stdout);
  includes(result.stdout, "PASS One actions: every action TLC lists fired in some run\n");
});

test("everystate reports only names, so the runner does not pass steps that share one", () => {
  const explore = explored([["Next", 5], ["Next", 7], ["Step", 8]], ["Next", "Step"]);
  const result = everystate(model(oneRun), explore);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, "NOTE One actions: not decided for each step named Next (lines 5, 7), as everystate reports only the name; "
    + "use TLC_ENGINE=tlc or give each step its own operator\n");
  excludes(result.stdout, "PASS One actions");

  const exempt = everystate(model([...oneRun, "unfired Next"]), explore);
  includes(exempt.stdout, "PASS One actions: every action everystate lists fired in some run; unfired exempts Next\n");

  const dead = everystate(model(oneRun), explored([["Next", 5], ["Next", 7]], []));
  assert.equal(dead.status, 1, dead.stdout + dead.stderr);
  includes(dead.stdout, "FAIL One action Next: never fired in any run (lines 5, 7)\n");
});

test("a listing that everystate wraps over lines is read as one on a line is", () => {
  const result = everystate(model(oneRun), explored([["Step", 5], ["Next", 7]], ["Step"], { wrapped: true }));
  assert.equal(result.status, 1, result.stdout + result.stderr);
  includes(result.stdout, "FAIL One action Next: never fired in any run (line 7)\n");
});

test("the HTML report holds a row for an action that never fired", () => {
  const dir = model(twoRuns);
  const report = join(dir, "report.html");
  const result = tlc(dir, resetNeverFires, { env: { TLC_HTML_REPORT: report } });
  assert.equal(result.status, 1, result.stdout);
  const html = readFileSync(report, "utf8");
  includes(html, '<span class="badge badge-fail">FAIL</span>');
  includes(html, "<tr><td>actions</td><td>One</td><td>Reset</td>");
  includes(html, "never fired in any run (line 8)");
});

test("unfired needs a spec line and one action name", () => {
  for (const [lines, diagnostic] of [
    [["unfired Reset", "spec One.tla", "run n=1 | N=1"], "FAIL unfired 'Reset' before any spec line\n"],
    [["spec One.tla", "unfired", "run n=1 | N=1"], "FAIL malformed unfired '': expected unfired <Action>\n"],
    [["spec One.tla", "unfired Reset Step", "run n=1 | N=1"], "FAIL malformed unfired 'Reset Step': expected unfired <Action>\n"],
  ]) {
    const result = tlc(model(lines), completed);
    assert.equal(result.status, 1, result.stdout);
    includes(result.stdout, diagnostic);
  }
});

test("everystate lists the actions in a postcondition and reads the fired ones from dump labels", () => {
  const result = everystate(model(twoRuns), explored([["Step", 5], ["Call", 6], ["Reset", 8]], ["Step", 'Call(\\"x\\")']));
  assert.equal(result.status, 1, result.stdout + result.stderr);
  includes(result.stdout, "FAIL One action Reset: never fired in any run (line 8)\n"
    + "SUMMARY 2 of 2 runs passed, 30 distinct states in total, 1 action never fired (everystate 0.4.6)\n");
  excludes(result.stdout, "Call");
});

// everystate lists a quantifier over an empty set as a step of the operator that holds it, at the quantifier itself.
// Line 7 of this module holds one, and a run with N=2 expands it into Fail.
function quantified(failLabels, { neitherExpands = false } = {}) {
  const dir = model(twoRuns);
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n\n\n\n\n\n\\E e \\in E : Fail(e)\n====\n");
  const empty = explored([["Step", 5], ["Next", 7]], ["Step"]);
  const full = explored([["Step", 5], ["Fail", 6]], ["Step", ...failLabels]);
  const explore = [
    'if grep -q "N = 1" "$cfg"; then',
    empty,
    "else",
    neitherExpands ? empty : full,
    "fi",
  ].join("\n");
  return everystate(dir, explore);
}

test("a quantifier that one run leaves empty and another expands is judged by its expansion, and the empty one noted", () => {
  const note = "NOTE One actions: not decided for Next (line 7), which only some runs list, "
    + "as everystate lists a quantifier over an empty set the same way; use TLC_ENGINE=tlc\n";
  const fired = quantified(["Fail(0)"]);
  assert.equal(fired.status, 0, fired.stdout + fired.stderr);
  includes(fired.stdout, note);

  const dead = quantified([]);
  assert.equal(dead.status, 1, dead.stdout + dead.stderr);
  includes(dead.stdout, "FAIL One action Fail: never fired in any run (line 6)\n");
  includes(dead.stdout, note);
});

// A set empty for only some values of an outer quantifier leaves such a step in every run, which TLC does not list.
// The same FAIL line follows a step that is really dead, so the hint says when to doubt it.
const standInHint = "; everystate also lists a quantifier over an empty set as a step, "
  + "so check with TLC_ENGINE=tlc if this set can be empty\n";

test("a quantifier that every run leaves empty never fired, and the line says to check with TLC", () => {
  const result = quantified([], { neitherExpands: true });
  assert.equal(result.status, 1, result.stdout + result.stderr);
  includes(result.stdout, `FAIL One action Next: never fired in any run (line 7)${standInHint}`);

  // One step of the name at a quantifier is enough for the hint.
  const mixed = everystate(model(oneRun, "\n\n\n\n\n\n\\E e \\in E : Fail(e)"), explored([["Next", 5], ["Next", 7]], []));
  includes(mixed.stdout, `FAIL One action Next: never fired in any run (lines 5, 7)${standInHint}`);
});

// Line 6 holds a real step that starts at a quantifier. Only the run whose set at line 7 holds a value lists it, and
// the other run lists a step at line 7 in its place. The listings alone cannot say which of the two is real.
const nestedModule = "\n\n\n\n\n\\E m \\in msgs : Drop(m)\n\\E f \\in F : Corrupt(f)";
function nested({ labels = [], lines = twoRuns, inline = [], body = sized } = {}) {
  const explore = [
    traced,
    'if grep -q "N = 1" "$cfg"; then',
    explored([["Step", 5], ["Next", 7], ...inline], ["Step", ...inline.map(([name]) => name)]),
    "else",
    explored([["Step", 5], ["Corrupt", 6], ...inline], ["Step", ...labels]),
    "fi",
  ].join("\n");
  const dir = model(lines, nestedModule);
  return Object.assign(everystate(dir, explore, body), { dir });
}
const undecided = (steps) => `NOTE One actions: not decided for ${steps}, which only some runs list, `
  + "as everystate lists a quantifier over an empty set the same way; use TLC_ENGINE=tlc\n";

test("a step at a quantifier that only some runs list is noted unless it fires", () => {
  const dead = nested();
  assert.equal(dead.status, 0, dead.stdout + dead.stderr);
  includes(dead.stdout, undecided("Corrupt (line 6), Next (line 7)"));
  excludes(dead.stdout, "PASS One actions");

  // Corrupt fires, and nothing says whether the step at line 7 stood for the empty set.
  const live = nested({ labels: ["Corrupt(1)"] });
  includes(live.stdout, undecided("Next (line 7)"));

  const exempt = nested({ lines: [...twoRuns, "unfired Corrupt"] });
  includes(exempt.stdout, undecided("Next (line 7)"));
});

const sharedName = (steps) => `NOTE One actions: not decided for each step named ${steps}, as everystate reports only the name; `
  + "use TLC_ENGINE=tlc or give each step its own operator\n";

test("a step that shares its name with one that fired does not count as having fired", () => {
  // An inline step named Next fires, which says nothing about the step at line 7 that shares the name.
  const result = nested({ inline: [["Next", 5]] });
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, undecided("Corrupt (line 6)"));
  includes(result.stdout, sharedName("Next (lines 5, 7)"));
  excludes(result.stdout, "PASS One actions");
});

test("an empty quantifier shares its name with the body that fills it, so both are noted", () => {
  // The body written under the quantifier is listed under the name of what everystate lists for the empty set.
  const dir = model(twoRuns, nestedModule);
  const explore = ['if grep -q "N = 1" "$cfg"; then', explored([["Step", 5], ["Next", 7]], ["Step"]), "else",
    explored([["Step", 5], ["Next", 5]], ["Step", "Next"]), "fi"].join("\n");
  const result = everystate(dir, explore);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, sharedName("Next (lines 5, 7)"));
  excludes(result.stdout, "PASS One actions");
});

test("exempting what an empty quantifier leaves does not pass the dead step under it", () => {
  // What the quantifier of line 7 leaves is in every run, and only the bigger run lists the step under it.
  const dir = model([...twoRuns, "unfired Next"], nestedModule);
  const explore = ['if grep -q "N = 1" "$cfg"; then', explored([["Step", 5], ["Next", 7]], ["Step"]), "else",
    explored([["Step", 5], ["Next", 7], ["Corrupt", 6]], ["Step"]), "fi"].join("\n");
  const result = everystate(dir, explore);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, undecided("Corrupt (line 6)"));
  excludes(result.stdout, "PASS One actions");
});

test("a dead step is noted although a live inline step shares its name with an empty quantifier", () => {
  // Lines 5 and 6 hold a live inline step and a dead one, both under the quantifier of line 7.
  const dir = model(twoRuns, "\n\n\n\n\\E k \\in a : Live(k)\n\\E m \\in msgs : Drop(m)\n\\E f \\in F : Corrupt(f)");
  const explore = ['if grep -q "N = 1" "$cfg"; then', explored([["Next", 7]], ["Next"]), "else",
    explored([["Next", 7], ["Next", 5], ["Corrupt", 6]], ["Next"]), "fi"].join("\n");
  const result = everystate(dir, explore);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, undecided("Corrupt (line 6)"));
  excludes(result.stdout, "PASS One actions");
});

test("a step that only a run over everystate's state limit lists is noted", () => {
  const body = `${constantN}\n${completed}\n[ "$n" = 2 ] && echo "600000 distinct states found" || echo "10 distinct states found"`;
  const result = nested({ body });
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, undecided("Corrupt (line 6), Next (line 7)"));
  assert.equal(readFileSync(join(result.dir, "calls"), "utf8"), "list 1\nlist 2\n1\n");
});

test("a run that lists no step still unseen is not explored again", () => {
  const dir = model(["spec One.tla", "run n=1 | N=1", "run n=2 | N=2", "run n=3 | N=3"], nestedModule);
  const explore = [
    traced,
    'if grep -q "N = 1" "$cfg"; then',
    explored([["Step", 5], ["Next", 7]], ["Step"]),
    "else",
    explored([["Step", 5], ["Fail", 5]], ["Step", "Fail(0)"]),
    "fi",
  ].join("\n");
  const result = everystate(dir, explore);
  includes(result.stdout, undecided("Next (line 7)"));
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "list 1\nlist 2\nlist 3\n1\n2\n");
});

// everystate names its root module for a step written in Spec, which for a listing is the wrapper, named anew each run.
test("a step that everystate places in its listing wrapper is one step of the spec's module", () => {
  const written = (labels) => explored([["Action", 7, "$token"]], labels);
  includes(everystate(model(twoRuns), written(["Action"])).stdout, "PASS One actions: every action everystate lists fired in some run\n");
  includes(everystate(model(twoRuns), written([])).stdout, "FAIL One action Action: never fired in any run (line 7)\n");

  // The quantifier at line 7 is read from the spec's module, so what everystate lists for the empty set is not failed.
  const dir = model(twoRuns, nestedModule);
  const explore = ['if grep -q "N = 1" "$cfg"; then', written([]), "else", explored([["Corrupt", 5]], ["Corrupt(1)"]), "fi"].join("\n");
  const result = everystate(dir, explore);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, undecided("Action (line 7)"));

  // A spec may only extend the module that defines Spec, and its steps written in Spec stand there.
  const extending = model(oneRun, "EXTENDS Lib");
  writeFileSync(join(extending, "Lib.tla"), `Spec == TRUE\n\n\n\n\n\n\\E f \\in F : Corrupt(f)\n`);
  includes(everystate(extending, written([])).stdout, `FAIL One action Action: never fired in any run (line 7 of Lib)${standInHint}`);
});

test("a step in everystate's wrapper is looked for in what the spec extends or instances", () => {
  const explore = ['if grep -q "N = 1" "$cfg"; then', explored([["Action", 7, "$token"]], []), "else",
    explored([["Corrupt", 5]], ["Corrupt(1)"]), "fi"].join("\n");
  // Other.tla defines Spec too, and in the second case Spec only names a formula that Lib writes.
  const layouts = [["EXTENDS Lib", "Spec == TRUE"], ["EXTENDS Lib\nSpec == Safety", "Safety == TRUE"], ["INSTANCE Lib", "Spec == TRUE"],
    ["EXTENDS Naturals, \\* numbers\n  (* the model *) Lib", "Spec == TRUE"]];
  for (const [spec, lib] of layouts) {
    const dir = model(twoRuns, spec);
    writeFileSync(join(dir, "Lib.tla"), `${lib}\n\n\n\n\n\n\\E f \\in F : Corrupt(f)\n`);
    writeFileSync(join(dir, "Other.tla"), "Spec == TRUE\n");
    const result = everystate(dir, explore);
    assert.equal(result.status, 0, `${spec}: ${result.stdout}${result.stderr}`);
    includes(result.stdout, undecided("Action (line 7 of Lib)"));
  }
});

test("a step of another module than the spec's is named with that module", () => {
  const lib = at("Dead", "line 6, col 1 to line 6, col 4 of module Lib", 0);
  includes(tlc(model(oneRun), [lib, completed].join("\n")).stdout, "FAIL One action Dead: never fired in any run (line 6 of Lib)\n");

  const shared = everystate(model(oneRun), explored([["Next", 5], ["Next", 6, "Lib"]], []));
  includes(shared.stdout, "FAIL One action Next: never fired in any run (line 5 and line 6 of Lib)\n");
});

test("everystate does not explore a run over its state limit again, and says what it left undecided", () => {
  const body = `${constantN}\n${completed}\n[ "$n" = 2 ] && echo "600000 distinct states found" || echo "10 distinct states found"`;
  const explore = [traced, explored([["Step", 5], ["Reset", 8]], ["Step"])].join("\n");
  const dir = model(twoRuns);
  const result = everystate(dir, explore, body);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, "NOTE One actions: not decided for Reset (line 8); everystate explores again only runs of up to 500000 states; use TLC_ENGINE=tlc\n");
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "list 1\nlist 2\n1\n");

  const allOver = everystate(model(["spec One.tla", "run n=2 | N=2"]), explore, body);
  assert.equal(allOver.status, 0, allOver.stdout + allOver.stderr);
  includes(allOver.stdout, "NOTE One actions: not checked, every run holds more than 500000 states; use TLC_ENGINE=tlc\n");
});
