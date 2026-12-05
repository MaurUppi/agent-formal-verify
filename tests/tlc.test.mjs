// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readdirSync, readFileSync, realpathSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { afterEach, test } from "node:test";
import { assertProcessStopped, command, disconnectProgress, excludes, fakeEverystate, fakeTlc, fixture, includes, logs, removeFixtures, root, run, scripts, untimed } from "./helpers.mjs";

afterEach(removeFixtures);

test("TLC setup names the release to fetch when the pinned JAR is missing, without downloading it", () => {
  const dir = fixture();
  command(dir, "curl", 'echo download >> "$TASK_TRACE"; exit 99');
  const result = run(dir, "setup.sh", ["tla"], { TLC_CACHE: join(dir, "cache") });
  assert.equal(result.status, 3);
  includes(result.stdout, "UNAVAILABLE " + join(dir, "cache/tla2tools-v1.7.4.jar") + " is missing");
  includes(result.stdout, "https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4");
  assert.equal(existsSync(join(dir, "calls")), false);
  assert.equal(existsSync(join(dir, "cache")), false);
});

test("TLC setup rejects a cached JAR that does not match the pin", () => {
  const dir = fixture();
  mkdirSync(join(dir, "cache"));
  writeFileSync(join(dir, "cache/tla2tools-v1.7.4.jar"), "truncated");
  const result = run(dir, "setup.sh", ["tla"], { TLC_CACHE: join(dir, "cache") });
  assert.equal(result.status, 3);
  includes(result.stdout, "UNAVAILABLE ");
  includes(result.stdout, "has sha256");
});

test("the global setup skill selects the pinned JAR even when verification uses everystate or TLC_JAR", () => {
  const skill = readFileSync(join(root, "skills/setup/SKILL.md"), "utf8");
  assert.match(skill, /^\s*TLC_ENGINE=tlc TLC_JAR= bash <skill-dir>\/scripts\/setup\.sh tla$/m);
});

test("an unversioned custom TLC JAR is identified by its digest in text and HTML", () => {
  const dir = fixture();
  const jar = join(dir, "custom.jar");
  const report = join(dir, "report.html");
  writeFileSync(jar, "unversioned build");
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\nrun one |\n");
  const java = command(dir, "unversioned-java", [
    '[ "$1" = "-version" ] && exit 0',
    '[[ "$*" == *"-help"* ]] && { echo "TLC - provides model checking"; exit 1; }',
    'echo "Model checking completed. No error has been found."',
  ].join("\n"));
  const result = run(dir, "tlc-matrix.sh", [join(dir, "One.matrix")], { JAVA: java, TLC_JAR: jar, TLC_HTML_REPORT: report });
  assert.equal(result.status, 0, result.stdout + result.stderr);
  const digest = createHash("sha256").update(readFileSync(jar)).digest("hex");
  const label = `TLC (custom JAR, version unreported, sha256 ${digest})`;
  assert.equal(result.stdout.split("\n")[0], "ENGINE " + label);
  includes(readFileSync(report, "utf8"), `<span>Engine: <code>${label}</code></span>`);
});

test("TLC verification reports a supplied JAR that does not exist", () => {
  const dir = fixture();
  const matrix = join(dir, "empty.matrix");
  writeFileSync(matrix, "");
  const result = run(dir, "tlc-matrix.sh", [matrix], { TLC_JAR: join(dir, "absent.jar") });
  assert.equal(result.status, 3);
  includes(result.stdout, "UNAVAILABLE ");
  includes(result.stdout, "does not exist");
});

test("TLC that cannot listen on a local port is unavailable to setup and to the matrix and mutation runners", () => {
  const dir = fixture();
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\nStep == x' = x + 1\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\ncheck INVARIANTS Small\nrun n=4 | N=4\nrun n=5 | N=5\n");
  writeFileSync(join(dir, "One.mutations"), "mutation skip\ndetects Small\n- x + 1\n+ x + 2\n");
  // TLC 1.7.4's output when a sandbox denies binding a socket.
  const java = fakeTlc(dir, [
    'echo run >> "$TASK_TRACE"',
    'echo "Error: TLC threw an unexpected exception."',
    'echo "The exception was a java.util.concurrent.ExecutionException"',
    'echo ": java.rmi.server.ExportException: Listen failed on port: 0; nested exception is: "',
    'printf "\\tjava.net.SocketException: Operation not permitted\\n"',
    'exit 255',
  ].join("\n"));
  const unavailable = "UNAVAILABLE TLC could not listen on a local port (java.rmi.server.ExportException), which it needs even on one machine; "
    + "run the check where processes may listen on localhost, such as outside a sandbox that denies network binding, "
    + "or with TLC_ENGINE=everystate, which opens no port";
  for (const [script, file] of [["tlc-matrix.sh", "One.matrix"], ["mutate.py", "One.mutations"]]) {
    const result = run(dir, script, [join(dir, file)], { JAVA: java, TLC_JAR: join(dir, "tools.jar") });
    assert.equal(result.status, 3, result.stdout + result.stderr);
    assert.equal(result.stdout, `ENGINE TLC 2.19 (custom JAR)\n${unavailable}\n`);
  }
  // Setup finds it with a one-state model, before the agent writes one, and removes that model.
  const tmp = join(dir, "tmp");
  const setup = run(dir, "setup.sh", ["tla"], { JAVA: java, TLC_JAR: join(dir, "tools.jar"), TMPDIR: tmp });
  assert.equal(setup.status, 3, setup.stdout + setup.stderr);
  assert.equal(setup.stdout, `${unavailable}\n`);
  assert.deepEqual(readdirSync(tmp), []);
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "run\nrun\nrun\n");
});

test("TLC setup checks one model, warns of low space once and leaves nothing in TMPDIR", () => {
  const dir = fixture();
  const tmp = join(dir, "tmp");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const java = fakeTlc(dir, 'echo run >> "$TASK_TRACE"\necho "Model checking completed. No error has been found."');
  const result = run(dir, "setup.sh", ["tla"], { JAVA: java, TLC_JAR: join(dir, "tools.jar"), TMPDIR: tmp, FORMAL_MIN_FREE_GIB: "999999" });
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.ok(result.stdout.startsWith(`READY TLC ${join(dir, "tools.jar")}\n`), result.stdout);
  includes(result.stdout, "\nWARN low free space");
  excludes(result.stderr, "WARN");
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "run\n");
  assert.deepEqual(readdirSync(tmp), []);
});

test("TLC setup reports a Java that does not run, and a JAR from which TLC does not start", () => {
  const dir = fixture();
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const noTlc = command(dir, "no-tlc", '[ "$1" = -version ] && exit 0\necho "Error: Could not find or load main class tlc2.TLC"; exit 1');
  for (const [java, reason] of [
    [join(dir, "absent-java"), "absent-java has no runtime; install a JDK"],
    [command(dir, "no-runtime", "exit 1"), "no-runtime has no runtime; install a JDK"],
    [noTlc, `tlc2.TLC cannot run from ${join(dir, "tools.jar")}`],
  ]) {
    const result = run(dir, "setup.sh", ["tla"], { JAVA: java, TLC_JAR: join(dir, "tools.jar") });
    assert.equal(result.status, 3, result.stdout + result.stderr);
    assert.ok(result.stdout.startsWith("UNAVAILABLE "), result.stdout);
    includes(result.stdout, reason);
  }
  const result = run(dir, "setup.sh", ["tla"], { JAVA: noTlc, TLC_JAR: join(dir, "tools.jar") });
  includes(result.stdout, "\nError: Could not find or load main class tlc2.TLC\n");
  const timeout = run(dir, "setup.sh", ["tla"], { TLC_JAR: join(dir, "tools.jar"), TLC_TIMEOUT: "bogus" });
  assert.equal(timeout.status, 3, timeout.stdout + timeout.stderr);
  assert.ok(timeout.stdout.startsWith("UNAVAILABLE TLC_TIMEOUT="), timeout.stdout);
});

test("TLC setup accepts a JAR whose TLC prints its help and exits non-zero", () => {
  const dir = fixture();
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const java = command(dir, "java", '[ "$1" = -version ] && exit 0\necho "TLC - provides model checking and simulation"; exit 1');
  const result = run(dir, "setup.sh", ["tla"], { JAVA: java, TLC_JAR: join(dir, "tools.jar") });
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, "READY TLC " + join(dir, "tools.jar"));
});

test("TLC setup accepts a Java whose output is not UTF-8", () => {
  const dir = fixture();
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const java = command(dir, "latin1-java", "printf 'Picked up _JAVA_OPTIONS: -Dx=\\351\\n' >&2\n[ \"$1\" = -version ] && exit 0\necho \"TLC - provides model checking and simulation\"");
  const result = run(dir, "setup.sh", ["tla"], { JAVA: java, TLC_JAR: join(dir, "tools.jar") });
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(result.stdout, "READY TLC " + join(dir, "tools.jar"));
});

test("TLC setup accepts an explicitly supplied local JAR", () => {
  const dir = fixture();
  const jar = join(dir, "local tools.jar");
  writeFileSync(jar, "user supplied");
  const result = run(dir, "setup.sh", ["tla"], { TLC_JAR: jar });
  assert.equal(result.status, 0);
  includes(result.stdout, "READY TLC " + jar);
});

function reduce(log) {
  return spawnSync("python3", [join(scripts, "tlc_trace.py"), join(logs, log)], { encoding: "utf8" });
}

test("the trace reducer shows only changed variables for an invariant violation", () => {
  const result = reduce("tlc-invariant.log");
  assert.equal(result.status, 0);
  assert.equal(result.stdout, [
    "--- state 1: Initial predicate",
    "    x = 0",
    "    y = 0",
    "--- state 2: Step",
    "    x = 1",
    "--- state 3: Step",
    "    x = 2",
    "    y = 1",
    "--- state 4: Step",
    "    x = 3",
    "",
  ].join("\n"));
});

test("the trace reducer keeps the lasso of a liveness counter-example", () => {
  const result = reduce("tlc-liveness.log");
  assert.equal(result.status, 0);
  includes(result.stdout, "--- state 3: Step\n    x = 2\n    y = 1\n--- Back to state 1");
});

test("the trace reducer prints a stuttering step as a state with no changes", () => {
  const result = reduce("tlc-stuttering.log");
  assert.equal(result.status, 0);
  assert.equal(result.stdout, [
    "--- state 1: Initial predicate",
    "    x = 0",
    '    y = "idle"',
    "--- state 2: Next",
    "    x = 1",
    '    y = "ready"',
    "--- state 3: Stuttering",
    "",
  ].join("\n"));
});

test("the trace reducer reads a one-variable spec and its multi-line values", () => {
  const result = reduce("tlc-one-variable.log");
  assert.equal(result.status, 0);
  includes(result.stdout, "--- state 1: Initial predicate\n    x = <<>>\n--- state 2: Next\n    x = << [ id |-> 0,");
  includes(result.stdout, "   [ id |-> 1,");
});

test("the trace reducer fails on a log without an error trace", () => {
  const result = reduce("lake-sorry.log");
  assert.equal(result.status, 1);
  assert.equal(result.stdout, "");
});

function parseTraceFile(path) {
  const script = [
    "import dataclasses, json, sys",
    `sys.path.insert(0, ${JSON.stringify(scripts)})`,
    "import tlc_trace",
    `with open(${JSON.stringify(path)}, encoding="utf-8", newline="") as f:`,
    "    trace = tlc_trace.parse(f)",
    "print(json.dumps(None if trace is None else dataclasses.asdict(trace)))",
  ].join("\n");
  const result = spawnSync("python3", ["-B", "-c", script], { cwd: root, encoding: "utf8" });
  assert.equal(result.status, 0, result.stderr);
  return JSON.parse(result.stdout);
}

function parseTraceText(text) {
  const script = [
    "import dataclasses, json, re, sys",
    `sys.path.insert(0, ${JSON.stringify(scripts)})`,
    "import tlc_trace",
    `trace = tlc_trace.parse(re.split(r"\\r\\n|\\r|\\n", ${JSON.stringify(text)}))`,
    "print(json.dumps(None if trace is None else dataclasses.asdict(trace)))",
  ].join("\n");
  const result = spawnSync("python3", ["-B", "-c", script], { cwd: root, encoding: "utf8" });
  assert.equal(result.status, 0, result.stderr);
  return JSON.parse(result.stdout);
}

test("tlc_trace.parse parses an invariant violation trace with changed diffs", () => {
  const trace = parseTraceFile(join(logs, "tlc-invariant.log"));
  assert.deepEqual(trace, {
    lasso: null,
    steps: [
      {
        number: 1,
        action: "Initial predicate",
        values: [["x", "0"], ["y", "0"]],
        changed: [
          { name: "x", old: null, new: "0" },
          { name: "y", old: null, new: "0" },
        ],
      },
      {
        number: 2,
        action: "Step",
        values: [["x", "1"], ["y", "0"]],
        changed: [{ name: "x", old: "0", new: "1" }],
      },
      {
        number: 3,
        action: "Step",
        values: [["x", "2"], ["y", "1"]],
        changed: [
          { name: "x", old: "1", new: "2" },
          { name: "y", old: "0", new: "1" },
        ],
      },
      {
        number: 4,
        action: "Step",
        values: [["x", "3"], ["y", "1"]],
        changed: [{ name: "x", old: "2", new: "3" }],
      },
    ],
  });
});

test("tlc_trace.parse parses liveness lasso with action and location stripped", () => {
  const trace = parseTraceFile(join(logs, "tlc-liveness.log"));
  assert.equal(trace.steps.length, 3);
  assert.deepEqual(trace.lasso, { target: 1, action: "Wrap" });
});

test("tlc_trace.parse parses Back to state without action label", () => {
  const trace = parseTraceText([
    "Error: Temporal properties were violated.",
    "Error: The following behavior constitutes a counter-example:",
    "State 1: <Init>",
    "/\\ x = 0",
    "State 2: <Step>",
    "/\\ x = 1",
    "Back to state 2",
  ].join("\n"));
  assert.equal(trace.steps.length, 2);
  assert.deepEqual(trace.lasso, { target: 2, action: "" });
});

test("tlc_trace.parse parses one-variable multi-line values, deadlock, reach, and returns None when absent", () => {
  const oneVar = parseTraceFile(join(logs, "tlc-one-variable.log"));
  assert.equal(oneVar.steps.length, 3);
  assert.deepEqual(oneVar.steps[0].values, [["x", "<<>>"]]);
  assert.ok(oneVar.steps[1].values[0][1].startsWith("<< [ id |-> 0,\n     payload |->"));
  assert.equal(oneVar.steps[1].changed[0].old, "<<>>");

  const deadlock = parseTraceFile(join(logs, "tlc-deadlock.log"));
  assert.deepEqual(deadlock, {
    lasso: null,
    steps: [{
      number: 1,
      action: "Initial predicate",
      values: [["x", "0"]],
      changed: [{ name: "x", old: null, new: "0" }],
    }],
  });

  const reach = parseTraceFile(join(logs, "tlc-reach.log"));
  assert.equal(reach.steps.length, 2);
  assert.equal(reach.steps[1].action, "Claim");
  assert.deepEqual(reach.steps[1].changed, [{ name: "next", old: "0", new: "1" }]);

  assert.equal(parseTraceFile(join(logs, "lake-sorry.log")), null);
});

test("tlc_trace.parse parses initial-state violations into a 1-step trace", () => {
  const trace = parseTraceFile(join(logs, "tlc-reach-initial.log"));
  assert.deepEqual(trace, {
    lasso: null,
    steps: [{
      number: 1,
      action: "Initial predicate",
      values: [["consumed", "0"], ["next", "0"]],
      changed: [
        { name: "consumed", old: null, new: "0" },
        { name: "next", old: null, new: "0" },
      ],
    }],
  });
});

test("tlc_trace.parse parses single-variable initial-state violation with CRLF endings", () => {
  const trace = parseTraceText([
    "Error: Invariant Inv is violated by the initial state:",
    "x = << 1,",
    "       2 >>",
    "",
    "Finished in 00s",
  ].join("\r\n"));
  assert.deepEqual(trace, {
    lasso: null,
    steps: [{
      number: 1,
      action: "Initial predicate",
      values: [["x", "<< 1,\n       2 >>"]],
      changed: [{ name: "x", old: null, new: "<< 1,\n       2 >>" }],
    }],
  });
});

test("tlc_trace.parse stops at post-trace text without appending trailing states or lassos", () => {
  const afterBlank = parseTraceText([
    "Error: Invariant Inv is violated.",
    "Error: The behavior up to this point is:",
    "State 1: <Init>",
    "/\\ x = 0",
    "",
    "State 2: <Step>",
    "/\\ x = 1",
    "",
    "2 states generated, 2 distinct states found, 0 states left on queue.",
    "Error: The following behavior constitutes a counter-example:",
    "State 3: <Bogus>",
    "/\\ x = 99",
    "Back to state 1: <BogusLoop>",
  ].join("\n"));
  assert.equal(afterBlank.steps.length, 2);
  assert.equal(afterBlank.lasso, null);

  const direct = parseTraceText([
    "Error: Invariant Inv is violated.",
    "Error: The behavior up to this point is:",
    "State 1: <Init>",
    "/\\ x = 0",
    "2 states generated, 1 distinct states found.",
    "State 2: <Bogus>",
    "/\\ x = 99",
  ].join("\n"));
  assert.equal(direct.steps.length, 1);
  assert.equal(direct.lasso, null);
});

test("tlc_trace.parse preserves previous variable values across an empty state", () => {
  const withBlank = parseTraceText([
    "Error: Temporal properties were violated.",
    "Error: The following behavior constitutes a counter-example:",
    "State 1: <Init>",
    "/\\ x = 0",
    "/\\ y = 1",
    "",
    "State 2: <Stuttering>",
    "",
    "State 3: <Step>",
    "/\\ x = 2",
    "/\\ y = 1",
  ].join("\n"));
  assert.equal(withBlank.steps.length, 3);
  assert.deepEqual(withBlank.steps[1].values, [["x", "0"], ["y", "1"]]);
  assert.deepEqual(withBlank.steps[1].changed, []);
  assert.deepEqual(withBlank.steps[2].changed, [{ name: "x", old: "0", new: "2" }]);

  const adjacent = parseTraceText([
    "Error: Temporal properties were violated.",
    "Error: The following behavior constitutes a counter-example:",
    "State 1: <Init>",
    "/\\ x = 0",
    "/\\ y = 1",
    "State 2: <Stuttering>",
    "State 3: <Step>",
    "/\\ x = 2",
    "/\\ y = 1",
  ].join("\n"));
  assert.equal(adjacent.steps.length, 3);
  assert.deepEqual(adjacent.steps[2].changed, [{ name: "x", old: "0", new: "2" }]);
});

test("tlc_trace.parse gives the stuttering step of a TLC liveness counter-example the state it repeats", () => {
  const trace = parseTraceFile(join(logs, "tlc-stuttering.log"));
  assert.equal(trace.lasso, null);
  assert.deepEqual(trace.steps.map((step) => step.number), [1, 2, 3]);
  assert.deepEqual(trace.steps[2], {
    number: 3,
    action: "Stuttering",
    values: [["x", "1"], ["y", '"ready"']],
    changed: [],
  });
});

// Run Python with tests/tlc_trace_agreement.py importable and return what it prints as JSON.
function traceAgreement(code, ...args) {
  const script = [
    "import json, sys",
    `sys.path.insert(0, ${JSON.stringify(join(root, "tests"))})`,
    "import tlc_trace_agreement",
    code,
  ].join("\n");
  const result = spawnSync("python3", ["-B", "-c", script, ...args], { cwd: root, encoding: "utf8" });
  assert.equal(result.status, 0, result.stderr);
  return JSON.parse(result.stdout);
}

test("tlc_trace.parse and reduce read the same trace from every TLC log fixture, apart from the named differences", () => {
  const names = readdirSync(logs).filter((name) => /^tlc-.*\.log$/.test(name)).sort();
  const found = traceAgreement([
    "found = {}",
    "for path in sys.argv[1:]:",
    "    with open(path, encoding='utf-8') as f:",
    "        found[path.rsplit('/', 1)[-1]] = tlc_trace_agreement.differences(f.read().split('\\n'))",
    "print(json.dumps(found))",
  ].join("\n"), ...names.map((name) => join(logs, name)));
  assert.deepEqual(found, {
    "tlc-deadlock.log": [[], []],
    "tlc-invariant.log": [[], []],
    "tlc-liveness.log": [["lasso location"], []],
    "tlc-one-variable.log": [[], []],
    "tlc-reach-initial.log": [["initial state"], []],
    "tlc-reach.log": [[], []],
    "tlc-stuttering.log": [["stuttering values"], []],
  });
});

test("tlc_trace.parse and reduce read the same trace from the fuzzer's generated logs", () => {
  const checked = traceAgreement([
    "import contextlib, random, types",
    // Only the fuzzing engine needs atheris; check_trace runs without it.
    "sys.modules['atheris'] = types.SimpleNamespace(instrument_imports=contextlib.nullcontext)",
    "import fuzz_tlc_trace",
    "rng = random.Random(294)",
    "for _ in range(2000):",
    "    fuzz_tlc_trace.check_trace(bytes(rng.randrange(256) for _ in range(rng.randrange(64))))",
    "print(2000)",
  ].join("\n"));
  assert.equal(checked, 2000);
});

test("the trace comparison reports a state that reduce prints after the end of parse's trace", () => {
  const log = [
    "Error: Invariant Inv is violated.",
    "Error: The behavior up to this point is:",
    "State 1: <Init>",
    "/\\ x = 0",
    "",
    "Progress(2) at 2026-11-27 04:01:23: 2 states generated",
    "State 2: <Next>",
    "/\\ x = 1",
  ].join("\n");
  const [named, other] = traceAgreement("print(json.dumps(tlc_trace_agreement.differences(sys.argv[1].split('\\n'))))", log);
  assert.deepEqual(named, []);
  assert.deepEqual(other, ["reduce() prints the states ['state 1: Init', 'state 2: Next'] and parse() reads ['state 1: Init']"]);
});

test("the trace comparison reports a lasso that reduce prints before the last state or with other text", () => {
  const trace = [
    "Error: The following behavior constitutes a counter-example:",
    "State 1: <Initial predicate>",
    "/\\ x = 0",
    "",
    "State 2: <Next line 1, col 1 to line 1, col 9 of module M>",
    "/\\ x = 1",
  ];
  const compare = (lasso) => traceAgreement(
    "print(json.dumps(tlc_trace_agreement.differences(sys.argv[1].split('\\n'))))",
    [...trace, lasso].join("\n"),
  );
  // With no blank line before it, reduce prints the lasso before the state it ends.
  assert.deepEqual(compare("Back to state 1: <Next line 1, col 1 to line 1, col 9 of module M>"), [[], [
    "reduce() prints the headers ['state 1: Initial predicate', 'Back to state 1: <Next line 1, col 1 to line 1, col 9 of module M>', "
      + "'state 2: Next'] and parse() reads the lasso 'Back to state 1: Next' after the last state",
  ]]);
  // reduce strips only the newline from a line, so a carriage return stays on the lasso it prints.
  assert.deepEqual(compare("\nBack to state 1\r"), [[], ["reduce() prints 'Back to state 1\\r' and parse() reads 'Back to state 1'"]]);
  assert.deepEqual(compare("\nBack to state 1"), [[], []]);
});

function matrixFixture(lines, java, log = "tlc-invariant.log") {
  const dir = fixture();
  for (const sub of ["a", "b"]) mkdirSync(join(dir, sub));
  writeFileSync(join(dir, "a/One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "a/Helper.tla"), "---- MODULE Helper ----\n====\n");
  writeFileSync(join(dir, "b/Two.tla"), "---- MODULE Two ----\n====\n");
  writeFileSync(join(dir, "checks.matrix"), lines.join("\n") + "\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const passing = 'echo "Model checking completed. No error has been found."; echo "4 distinct states found"';
  return {
    dir,
    matrix: (args = []) => run(dir, "tlc-matrix.sh", [join(dir, "checks.matrix"), ...args], {
      JAVA: fakeTlc(dir, java ?? passing),
      TLC_JAR: join(dir, "tools.jar"),
      TLC_LOG: join(logs, log),
    }),
  };
}

test("the matrix runner reduces the trace of an invariant violation", () => {
  const { matrix } = matrixFixture(["spec a/One.tla", "check INVARIANTS Small", "run n=4 | N=4"], 'cat "$TLC_LOG"; exit 12');
  const result = matrix();
  assert.equal(result.status, 1);
  includes(untimed(result.stdout), "FAIL One n=4 in <t>s: Error: Invariant Small is violated.");
  includes(result.stdout, "--- state 4: Step\n    x = 3\n");
  excludes(result.stdout, "/\\ y = 1");
});

test("the matrix runner reports the final state count, not a progress line's", () => {
  const { matrix } = matrixFixture(["spec a/One.tla", "run n=450 | N=450"], [
    'echo "Progress(294) at 2026-10-01 17:24:40: 12,610,693 states generated (12,610,693 s/min), 4,246,783 distinct states found (4,246,783 ds/min), 43,235 states left on queue."',
    'echo "Model checking completed. No error has been found."',
    'echo "274591352 states generated, 91733851 distinct states found, 0 states left on queue."',
  ].join("\n"));
  assert.equal(untimed(matrix().stdout), "ENGINE TLC 2.19 (custom JAR)\nPASS One n=450 91733851 distinct states found in <t>s\nPASS One actions: every action TLC lists fired in some run\nSUMMARY 1 of 1 runs passed, 91733851 distinct states in total\n");
});

test("a passing run's line ends with its wall time and the SUMMARY line has none", () => {
  const { matrix } = matrixFixture(["spec a/One.tla", "run n=1 | N=1"]);
  assert.match(matrix().stdout, /^ENGINE .*\nPASS One n=1 4 distinct states found in \d+\.\ds\nPASS One actions: every action TLC lists fired in some run\nSUMMARY 1 of 1 runs passed, 4 distinct states in total\n$/);
});

test("a failing run's line gives its wall time before the colon", () => {
  const { matrix } = matrixFixture(["spec a/One.tla", "check INVARIANTS Small", "run n=4 | N=4"], 'cat "$TLC_LOG"; exit 12');
  assert.match(matrix().stdout, /^FAIL One n=4 in \d+\.\ds: Error: Invariant Small is violated\.$/m);
});

test("the matrix runner totals the passing runs and their state counts", () => {
  const { matrix } = matrixFixture(
    ["spec a/One.tla", "run small | N=1", "run large | N=2", "spec a/Gone.tla", "run lost | N=1"],
    'echo "Model checking completed. No error has been found."; echo "9,000 states generated, 1,204 distinct states found, 0 states left on queue."',
  );
  const result = matrix();
  assert.equal(result.status, 1);
  includes(result.stdout, "SUMMARY 2 of 3 runs passed, 2408 distinct states in total\n");
});

test("the matrix runner gives each run only its own spec directory's modules", () => {
  const { dir, matrix } = matrixFixture(
    ["spec a/One.tla", "run first | N=1", "\t", "spec b/Two.tla", "run second |"],
    'for last; do :; done; ls "$(dirname "$last")" | grep tla$ | tr "\\n" " " >> "$TASK_TRACE"; echo >> "$TASK_TRACE"\n' +
      'echo "Model checking completed. No error has been found."',
  );
  const result = matrix();
  excludes(result.stdout, "unknown directive");
  assert.equal(result.status, 0);
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "Helper.tla One.tla \nTwo.tla \n");
});

test("matrix checks affect only subsequent runs and reset at the next spec", () => {
  const { dir, matrix } = matrixFixture([
    "spec a/One.tla", "check INVARIANTS Early", "run first | N=1",
    "check PROPERTIES Later", "run second | N=2", "spec a/One.tla", "run third | N=3",
  ], [
    "for last; do :; done",
    'grep -E "^(INVARIANTS|PROPERTIES)" "$(dirname "$last")/MC.cfg" >> "$TASK_TRACE"',
    'echo END >> "$TASK_TRACE"',
    'echo "Model checking completed. No error has been found."',
  ].join("\n"));
  assert.equal(matrix().status, 0);
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "INVARIANTS Early\nEND\nINVARIANTS Early\nPROPERTIES Later\nEND\nEND\n");
});

test("the matrix runner reports a missing spec in one line without starting TLC", () => {
  const { dir, matrix } = matrixFixture(["spec a/Gone.tla", "run only | N=1"], 'echo started >> "$TASK_TRACE"');
  const result = matrix();
  assert.equal(result.status, 1);
  assert.equal(result.stdout, "ENGINE TLC 2.19 (custom JAR)\nFAIL Gone only: spec a/Gone.tla not found\nSUMMARY 0 of 1 runs passed, 0 distinct states in total\n");
  assert.equal(result.stderr, "");
  assert.equal(existsSync(join(dir, "calls")), false);
});

test("the matrix runner names the matrix when it has no runs and the filter when none match", () => {
  const { dir, matrix } = matrixFixture(["spec a/One.tla"]);
  assert.equal(matrix().stdout, `ENGINE TLC 2.19 (custom JAR)\nFAIL no run in ${join(dir, "checks.matrix")}\n`);
  assert.equal(matrix(["absent"]).stdout, `ENGINE TLC 2.19 (custom JAR)\nFAIL no run matching 'absent' in ${join(dir, "checks.matrix")}\n`);
});

test("the matrix runner fails a check line that no spec would keep", () => {
  const { matrix } = matrixFixture(["check INVARIANTS Small", "spec a/One.tla", "run n=4 | N=4"]);
  const result = matrix();
  assert.equal(result.status, 1);
  includes(result.stdout, "FAIL check 'INVARIANTS Small' before any spec line");
});

test("the matrix runner reads a matrix that holds bytes that are not UTF-8", () => {
  const { dir, matrix } = matrixFixture([]);
  writeFileSync(join(dir, "checks.matrix"), Buffer.concat([Buffer.from("# caf"), Buffer.from([0xe9]), Buffer.from("\nspec a/One.tla\nrun n=1 | N=1\n")]));
  const result = matrix();
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(untimed(result.stdout), "PASS One n=1 4 distinct states found in <t>s\n");
});

test("the matrix runner fails a run line without a bar instead of inventing a constant", () => {
  const { dir, matrix } = matrixFixture(["spec a/One.tla", "run n=4"], 'echo started >> "$TASK_TRACE"');
  const result = matrix();
  assert.equal(result.status, 1);
  includes(result.stdout, "FAIL run 'n=4' has no | before its constants");
  assert.equal(existsSync(join(dir, "calls")), false);
});

test("malformed constant bindings fail the run and baseline while later valid bindings reach TLC intact", () => {
  const invalid = ["Mode", "Mode=", "=Mode"];
  const { dir, matrix } = matrixFixture([
    "spec a/One.tla",
    ...invalid.map(token => `run bad | N=1 ${token}`),
    'run valid | Mode=Mode   Workers={a,b}  Token="a=b"',
  ], [
    'for last; do :; done',
    'cat "$(dirname "$last")/MC.cfg" >> "$TASK_TRACE"',
    'echo "Model checking completed. No error has been found."',
  ].join("\n"));
  const result = matrix();
  assert.equal(result.status, 1, result.stdout);
  const record = join(dir, "baseline.json");
  const baseline = run(dir, "baseline.py", ["record", record, join(dir, "checks.matrix")]);
  assert.equal(baseline.status, 1, baseline.stdout);
  for (const token of invalid) {
    const diagnostic = `malformed constant '${token}' in run 'bad': expected Name=Value`;
    includes(result.stdout, diagnostic);
    includes(baseline.stdout, diagnostic);
  }
  assert.equal(existsSync(record), false);
  includes(result.stdout, "PASS One valid");
  assert.equal(readFileSync(join(dir, "calls"), "utf8").trimEnd(),
    'CONSTANTS\n  Mode = Mode\n  Workers = {a,b}\n  Token = "a=b"\nSPECIFICATION Spec');
});

test("an existing JAR whose TLC entry point cannot run is unavailable", () => {
  const dir = fixture();
  const jar = join(dir, "bad.jar");
  writeFileSync(jar, "not a jar");
  const matrix = join(dir, "One.matrix");
  writeFileSync(matrix, "spec One.tla\nrun n=1 | N=1\n");
  const java = command(dir, "bad-java", '[ "$1" = "-version" ] && exit 0\necho "Could not find or load main class tlc2.TLC" >&2; exit 1');
  for (const [script, args] of [["setup.sh", ["tla"]], ["tlc-matrix.sh", [matrix]]]) {
    const result = run(dir, script, args, { JAVA: java, TLC_JAR: jar });
    assert.equal(result.status, 3, result.stdout);
    assert.ok(result.stdout.startsWith("UNAVAILABLE "), result.stdout);
    includes(result.stdout, "tlc2.TLC");
    excludes(result.stdout, "READY");
    excludes(result.stdout, "SUMMARY");
  }
});

test("the pinned TLC help command may return 1 after printing its help", () => {
  const dir = fixture();
  const jar = join(dir, "tools.jar");
  writeFileSync(jar, "supplied");
  const java = command(dir, "help-java", '[ "$1" = "-version" ] && exit 0\necho "TLC - provides model checking and simulation of TLA+ specifications - Version 2.19"; exit 1');
  const result = run(dir, "setup.sh", ["tla"], { JAVA: java, TLC_JAR: jar });
  assert.equal(result.status, 0, result.stdout);
  includes(result.stdout, "READY TLC");
});

const reachJava = [
  'for last; do :; done',
  'dir=$(dirname "$last")',
  'if grep -q "^INVARIANT Reach" "$dir/MC.cfg"; then',
  '  name=$(sed -n "s/^INVARIANT //p" "$dir/MC.cfg")',
  '  sed "s/ReachNegated/$name/g" "$TLC_LOG"',
  '  exit 12',
  'fi',
  'echo "Model checking completed. No error has been found."',
  'echo "4 distinct states found"',
].join("\n");

const reachFixture = (lines, java = reachJava, log = "tlc-reach.log") => matrixFixture(lines, java, log);

test("reach checks report the shortest witness and count separately", () => {
  const { matrix } = reachFixture(["spec a/One.tla", "reach Full | n=1", "run n=1 | N=1"]);
  const result = matrix();
  assert.equal(result.status, 0);
  includes(result.stdout, "PASS One reach Full n=1: shortest trace 2 states (1 transitions)");
  includes(result.stdout, "SUMMARY 1 of 1 runs passed, 1 of 1 reach checks passed, 4 distinct states in total");
});

test("reach checks recognize an initial-state witness", () => {
  const { matrix } = reachFixture(["spec a/One.tla", "reach Full | n=1", "run n=1 | N=1"], reachJava, "tlc-reach-initial.log");
  const result = matrix();
  assert.equal(result.status, 0);
  includes(result.stdout, "shortest trace 1 states (0 transitions)");
});

test("an exhaustive reach search without a witness fails", () => {
  const { matrix } = reachFixture(["spec a/One.tla", "reach Full | n=1", "run n=1 | N=1"], 'echo "Model checking completed. No error has been found."');
  const result = matrix();
  assert.equal(result.status, 1);
  includes(result.stdout, "FAIL One reach Full n=1: the model never reaches this state");
  includes(result.stdout, "0 of 1 reach checks passed");
});

test("reach parsing rejects missing spec, operator, separator, or label", () => {
  for (const directive of ["reach Full | n=1", "spec a/One.tla\nreach Full", "spec a/One.tla\nreach Full |", "spec a/One.tla\nreach | n=1"]) {
    const { matrix } = reachFixture([directive, "spec a/One.tla", "run n=1 | N=1"]);
    assert.equal(matrix().status, 1, directive);
  }
});

test("reach reports unmatched labels and resets at the next spec", () => {
  const { matrix } = reachFixture(["spec a/One.tla", "reach Full | absent", "run n=1 | N=1", "spec b/Two.tla", "run absent | N=1"]);
  const result = matrix();
  assert.equal(result.status, 1);
  includes(result.stdout, "reach Full: no run matching 'absent'");
  excludes(result.stdout, "PASS Two reach");
});

test("reach chooses the first matching run even when declared after it", () => {
  const { dir, matrix } = reachFixture(["spec a/One.tla", "run n=1 first | N=1", "run n=1 second | N=2", "reach Full | n=1"],
    'for last; do :; done\ngrep "N =" "$(dirname "$last")/MC.cfg" >> "$TASK_TRACE"\n' + reachJava);
  assert.equal(matrix().status, 0);
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "  N = 1\n  N = 2\n  N = 1\n");
  const filtered = matrix(["second"]);
  assert.equal(filtered.status, 0);
  excludes(filtered.stdout, "PASS One reach");
});

test("reach uses one worker and disables deadlock only for witness searches", () => {
  const { dir, matrix } = reachFixture(["spec a/One.tla", "reach Full | n=1", "run n=1 | N=1"],
    'printf "%s\\n" "$*" >> "$TASK_TRACE"\n' + reachJava);
  assert.equal(matrix().status, 0);
  const calls = readFileSync(join(dir, "calls"), "utf8").trim().split("\n");
  excludes(calls[0], "-deadlock");
  includes(calls[1], "-workers 1");
  includes(calls[1], "-deadlock");
});

test("each TLC run gets its own existing java.io.tmpdir", () => {
  const { dir, matrix } = matrixFixture(["spec a/One.tla", "run first | N=1", "run second | N=2"], [
    'for arg; do case "$arg" in -Djava.io.tmpdir=*) tmp=${arg#-Djava.io.tmpdir=}; [ -d "$tmp" ] && echo "$tmp" >> "$TASK_TRACE";; esac; done',
    'echo "Model checking completed. No error has been found."',
    'echo "4 distinct states found"',
  ].join("\n"));
  assert.equal(matrix().status, 0);
  const tmpdirs = existsSync(join(dir, "calls")) ? readFileSync(join(dir, "calls"), "utf8").trim().split("\n") : [];
  assert.equal(tmpdirs.length, 2, `java.io.tmpdir per launch: ${JSON.stringify(tmpdirs)}`);
  assert.notEqual(tmpdirs[0], tmpdirs[1]);
});

test("reach does not confuse a runtime error with an unreachable state", () => {
  const { matrix } = reachFixture(["spec a/One.tla", "reach Full | n=1", "run n=1 | N=1"], 'echo "Error: undefined operator Full"; exit 1');
  const result = matrix();
  assert.equal(result.status, 1);
  excludes(result.stdout, "the model never reaches this state");
  includes(result.stdout, "undefined operator Full");
});

test("reach searches do not inherit ordinary checks", () => {
  const { dir, matrix } = reachFixture(["spec a/One.tla", "check INVARIANTS Small", "check PROPERTIES Ends", "reach Full | n=1", "run n=1 | N=1"],
    'for last; do :; done\ngrep -E "^(INVARIANT|PROPERT)" "$(dirname "$last")/MC.cfg" >> "$TASK_TRACE"\n' + reachJava);
  assert.equal(matrix().status, 0);
  const checks = readFileSync(join(dir, "calls"), "utf8").trim().split("\n");
  assert.equal(checks.length, 3);
  assert.equal(checks[0], "INVARIANTS Small");
  assert.equal(checks[1], "PROPERTIES Ends");
  assert.match(checks[2], /^INVARIANT Reach[a-f0-9]+Negated$/);
});

test("a different invariant violation cannot pass a reach check", () => {
  const { matrix } = reachFixture(["spec a/One.tla", "reach Full | n=1", "run n=1 | N=1"], 'echo "Error: Invariant Other is violated."; echo "State 1: <Init>"; exit 12');
  const result = matrix();
  assert.equal(result.status, 1);
  excludes(result.stdout, "PASS One reach");
  excludes(result.stdout, "the model never reaches this state");
});

test("the matrix runner rejects empty or unsupported checks", () => {
  for (const check of ["check", "check INVARIANTS", "check UNKNOWN Small"]) {
    const { matrix } = matrixFixture(["spec a/One.tla", check, "run n=1 | N=1"]);
    const result = matrix();
    assert.equal(result.status, 1);
    includes(result.stdout, "malformed check");
  }
});

// Record each launch's SYMMETRY line, or none, and its check lines, then answer as reachJava does.
const symmetryJava = [
  'for last; do :; done',
  'cfg="$(dirname "$last")/MC.cfg"',
  '{ grep "^SYMMETRY" "$cfg" || echo none; grep -E "^(INVARIANT|PROPERT)" "$cfg"; echo END; } >> "$TASK_TRACE"',
  reachJava,
].join("\n");

test("a symmetry line adds SYMMETRY to each run and reach check of its section, wherever it stands", () => {
  const { dir, matrix } = reachFixture([
    "spec a/One.tla", "run first | N=1", "reach Full | first", "symmetry Perms", "check INVARIANTS Small", "run second | N=2",
    "spec b/Two.tla", "run third | N=3",
  ], symmetryJava);
  const result = matrix();
  assert.equal(result.status, 0, result.stdout);
  const calls = readFileSync(join(dir, "calls"), "utf8").split("END\n");
  assert.deepEqual(calls.slice(0, 2), ["SYMMETRY Perms\n", "SYMMETRY Perms\nINVARIANTS Small\n"]);
  assert.match(calls[2], /^SYMMETRY Perms\nINVARIANT Reach[a-f0-9]+Negated\n$/);
  assert.deepEqual(calls.slice(3), ["none\n", ""]);
  assert.match(result.stdout, /^PASS One first 4 distinct states found under symmetry Perms in \d+\.\ds$/m);
  assert.equal(untimed(result.stdout), [
    "ENGINE TLC 2.19 (custom JAR)",
    "PASS One first 4 distinct states found under symmetry Perms in <t>s",
    "PASS One second 4 distinct states found under symmetry Perms in <t>s",
    "PASS One reach Full first under symmetry Perms: shortest trace 2 states (1 transitions)",
    "PASS Two third 4 distinct states found in <t>s",
    "PASS One actions: every action TLC lists fired in some run",
    "PASS Two actions: every action TLC lists fired in some run",
    "SUMMARY 3 of 3 runs passed, 1 of 1 reach checks passed, 12 distinct states in total",
    "",
  ].join("\n"));
});

test("a failing run or reach check under symmetry names the operator before the colon", () => {
  const { matrix } = reachFixture(["spec a/One.tla", "symmetry Perms", "check INVARIANTS Small", "reach Full | n=4", "run n=4 | N=4"], [
    'for last; do :; done',
    'grep -q "^INVARIANT Reach" "$(dirname "$last")/MC.cfg" && { echo "Model checking completed. No error has been found."; exit 0; }',
    'cat "$TLC_LOG"; exit 12',
  ].join("\n"), "tlc-invariant.log");
  const result = matrix();
  assert.equal(result.status, 1, result.stdout);
  assert.match(result.stdout, /\nFAIL One n=4 under symmetry Perms in \d+\.\ds: Error: Invariant Small is violated\.\n/);
  includes(result.stdout, "\nFAIL One reach Full n=4 under symmetry Perms: the model never reaches this state\n");
});

test("a section that checks a property refuses symmetry in either line order and runs without it", () => {
  for (const lines of [
    ["spec a/One.tla", "symmetry Perms", "check INVARIANTS Small", "check PROPERTIES Ends Live", "run n=1 | N=1"],
    ["spec a/One.tla", "check INVARIANTS Small", "check PROPERTY Ends", "check PROPERTY Live", "run n=1 | N=1", "symmetry Perms"],
  ]) {
    const { dir, matrix } = matrixFixture(lines, symmetryJava);
    const result = matrix();
    assert.equal(result.status, 1, result.stdout);
    const liveness = lines.filter(line => line.startsWith("check PROPERT")).map(line => line.slice(6)).join("; ");
    assert.ok(result.stdout.startsWith(`ENGINE TLC 2.19 (custom JAR)\nFAIL symmetry Perms in the a/One.tla section, which checks ${liveness}: `
      + "TLC can miss a liveness violation under symmetry, so the section runs without it; check the properties in a section without symmetry\n"
      + "PASS One n=1"), result.stdout);
    excludes(readFileSync(join(dir, "calls"), "utf8"), "SYMMETRY");
    const record = join(dir, "baseline.json");
    const baseline = run(dir, "baseline.py", ["record", record, join(dir, "checks.matrix")]);
    assert.equal(baseline.status, 1, baseline.stdout);
    includes(baseline.stdout, "FAIL symmetry Perms in the a/One.tla section");
    assert.equal(existsSync(record), false);
  }
});

test("the matrix runner fails a malformed, misplaced or repeated symmetry line and applies none", () => {
  for (const [lines, diagnostic] of [
    [["symmetry Perms", "spec a/One.tla"], "FAIL symmetry 'Perms' before any spec line\n"],
    [["spec a/One.tla", "symmetry"], "FAIL malformed symmetry '': expected symmetry <Operator>\n"],
    [["spec a/One.tla", "symmetry Perms", "symmetry Other"],
      "FAIL symmetry lines Perms, Other in one a/One.tla section, which runs without symmetry; give it one symmetry line\n"],
  ]) {
    const { dir, matrix } = matrixFixture([...lines, "run n=1 | N=1"], symmetryJava);
    const result = matrix();
    assert.equal(result.status, 1, result.stdout);
    includes(result.stdout, diagnostic);
    assert.equal(readFileSync(join(dir, "calls"), "utf8"), "none\nEND\n");
  }
});

// The fake engine records each run and passes it, so a line that reaches the cfg unchecked exits 0.
const recordingPass = 'echo started >> "$TASK_TRACE"; echo "Model checking completed. No error has been found."; echo "4 distinct states found"';

function engineEnv(dir, engineName) {
  return engineName === "everystate"
    ? { TLC_ENGINE: "everystate", EVERYSTATE: fakeEverystate(dir, recordingPass), JAVA: join(dir, "no-such-java") }
    : { JAVA: fakeTlc(dir, recordingPass), TLC_JAR: join(dir, "tools.jar") };
}

const backslashProblem = "holds a backslash inside a string, which TLC and everystate read differently";

// Each line can add a statement to the cfg that TLC or everystate reads, hide the statements after it,
// or give TLC and everystate different models.
const cfgInjections = [
  ["check INVARIANTS Small PROPERTIES Bogus", "check name 'PROPERTIES' is a cfg keyword"],
  ["check INVARIANTS TYPE", "check name 'TYPE' is a cfg keyword"],
  ["check PROPERTIES TYPE_CONSTRAINT", "check name 'TYPE_CONSTRAINT' is a cfg keyword"],
  ["check INVARIANTS _POSSIBLE", "check name '_POSSIBLE' is a cfg keyword"],
  ["check INVARIANTS ENABLED", "check name 'ENABLED' is a TLA+ reserved word"],
  ["check INVARIANTS Small(**)", "check name 'Small(**)' is not a TLA+ identifier"],
  ["check INVARIANTS WF_vars", "check name 'WF_vars' is not a TLA+ identifier"],
  ["reach CONSTANTS | n=1", "reach operator 'CONSTANTS' is a TLA+ reserved word"],
  ["reach Full() | n=1", "reach operator 'Full()' is not a TLA+ identifier"],
  ["symmetry PROPERTIES", "symmetry operator 'PROPERTIES' is a cfg keyword"],
  ["symmetry LET", "symmetry operator 'LET' is a TLA+ reserved word"],
  ["symmetry Perms()", "symmetry operator 'Perms()' is not a TLA+ identifier"],
  ["symmetry Perms PROPERTIES Live", "symmetry operator 'Perms PROPERTIES Live' is not a TLA+ identifier"],
  ["run bad | N=1 FailAt={}PROPERTIES(**)Bogus",
    "constant 'FailAt={}PROPERTIES(**)Bogus' in run 'bad' holds the cfg keyword PROPERTIES outside a whole value or set element"],
  // TLC 1.7.4 and everystate 0.4.6 both pass this run, reading CONSTANT as the start of a second CONSTANTS statement.
  ["run bad | N=1 FailAt={}CONSTANT", "constant 'FailAt={}CONSTANT' in run 'bad' holds the cfg keyword CONSTANT outside a whole value or set element"],
  ["run bad | N=1 Mode=x,INIT", "constant 'Mode=x,INIT' in run 'bad' holds the cfg keyword INIT outside a whole value or set element"],
  ["run bad | N=1 Mode=INIT}", "constant 'Mode=INIT}' in run 'bad' holds the cfg keyword INIT outside a whole value or set element"],
  ["run bad | N=1 Mode={INIT", "constant 'Mode={INIT' in run 'bad' holds the cfg keyword INIT outside a whole value or set element"],
  ['run bad | N=1 Tag="x"CONSTANT', `constant 'Tag="x"CONSTANT' in run 'bad' holds the cfg keyword CONSTANT outside a whole value or set element`],
  ['run bad | N=1 Mode={"a"INIT}', `constant 'Mode={"a"INIT}' in run 'bad' holds the cfg keyword INIT outside a whole value or set element`],
  ["run bad | N=1 FailAt={}\\*", "constant 'FailAt={}\\*' in run 'bad' holds the comment opener \\*"],
  ["run bad | N=1 FailAt=(*", "constant 'FailAt=(*' in run 'bad' holds the comment opener (*"],
  ['run bad | N=1 Tag="a', `constant 'Tag="a' in run 'bad' opens a string that it does not close`],
  ['run bad | N=1 Tag="#1"', `constant 'Tag="' in run 'bad' opens a string that it does not close`],
  // TLC 1.7.4 reads "a\"b" as 4 characters and everystate 0.4.6 as 3, and TLC stops on "a\qb", which everystate reads as "aqb".
  ['run bad | N=1 Tag="a\\"b"', `constant 'Tag="a\\"b"' in run 'bad' ${backslashProblem}`],
  ['run bad | N=1 Tag={"a\\qb",Other}', `constant 'Tag={"a\\qb",Other}' in run 'bad' ${backslashProblem}`],
  ['run bad | N=1 Note="a\\"PROPERTIES"', `constant 'Note="a\\"PROPERTIES"' in run 'bad' ${backslashProblem}`],
  ["run bad | N=1 PROPERTIES(**)Bogus(**)CONSTANT(**)FailAt={}",
    "constant name 'PROPERTIES(**)Bogus(**)CONSTANT(**)FailAt' in run 'bad' is not a TLA+ identifier"],
  ["run bad | PROPERTIES=1", "constant name 'PROPERTIES' in run 'bad' is a cfg keyword"],
];

test("the matrix runner exits 2 before any run on a name or constant that could change the cfg, with either engine", () => {
  for (const [line, problem] of cfgInjections) {
    const { dir } = matrixFixture(["spec a/One.tla", line, "run n=1 | N=1"]);
    const matrix = join(dir, "checks.matrix");
    for (const engineName of ["tlc", "everystate"]) {
      const result = run(dir, "tlc-matrix.sh", [matrix], engineEnv(dir, engineName));
      assert.equal(result.status, 2, `${engineName}: ${line}\n${result.stdout}${result.stderr}`);
      assert.equal(result.stdout, `FAIL ${matrix}:2: ${problem}\n`);
      assert.equal(existsSync(join(dir, "calls")), false, `${engineName}: ${line}`);
    }
  }
});

test("mutate.py exits 2 and baseline.py fails on the issue's check line and run constant before TLC runs", () => {
  const dir = realpathSync(fixture());
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\nStep == x' = x + 1\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\ncheck INVARIANTS Small PROPERTIES Bogus\nrun n=1 | N=1 FailAt={}PROPERTIES(**)Bogus\n");
  writeFileSync(join(dir, "One.mutations"), "mutation skip\ndetects Small\n- x + 1\n+ x + 2\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const matrix = join(dir, "One.matrix");
  const problems = [
    `${matrix}:2: check name 'PROPERTIES' is a cfg keyword`,
    `${matrix}:3: constant 'FailAt={}PROPERTIES(**)Bogus' in run 'n=1' holds the cfg keyword PROPERTIES outside a whole value or set element`,
  ];
  for (const engineName of ["tlc", "everystate"]) {
    const result = run(dir, "mutate.py", [join(dir, "One.mutations")], engineEnv(dir, engineName));
    assert.equal(result.status, 2, `${engineName}\n${result.stdout}${result.stderr}`);
    assert.equal(result.stdout, problems.map(problem => `FAIL ${problem}\n`).join(""));
  }
  const record = join(dir, "baseline.json");
  const baseline = run(dir, "baseline.py", ["record", record, matrix]);
  assert.equal(baseline.status, 1, baseline.stdout + baseline.stderr);
  assert.equal(baseline.stdout, `FAIL baseline: ${problems.join("\n")}\n`);
  assert.equal(existsSync(record), false);
  assert.equal(existsSync(join(dir, "calls")), false);
});

test("mutate.py exits 2 and baseline.py fails on a backslash in a string constant before TLC runs", () => {
  const dir = realpathSync(fixture());
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\nStep == x' = x + 1\n====\n");
  writeFileSync(join(dir, "One.matrix"), 'spec One.tla\ncheck INVARIANTS Small\nrun n=1 | N=1 Tag="a\\"b"\n');
  writeFileSync(join(dir, "One.mutations"), "mutation skip\ndetects Small\n- x + 1\n+ x + 2\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const matrix = join(dir, "One.matrix");
  const problem = `${matrix}:3: constant 'Tag="a\\"b"' in run 'n=1' ${backslashProblem}`;
  for (const engineName of ["tlc", "everystate"]) {
    const result = run(dir, "mutate.py", [join(dir, "One.mutations")], engineEnv(dir, engineName));
    assert.equal(result.status, 2, `${engineName}\n${result.stdout}${result.stderr}`);
    assert.equal(result.stdout, `FAIL ${problem}\n`);
  }
  const record = join(dir, "baseline.json");
  const baseline = run(dir, "baseline.py", ["record", record, matrix]);
  assert.equal(baseline.status, 1, baseline.stdout + baseline.stderr);
  assert.equal(baseline.stdout, `FAIL baseline: ${problem}\n`);
  assert.equal(existsSync(record), false);
  assert.equal(existsSync(join(dir, "calls")), false);
});

test("names and constants that only contain a cfg keyword or a quote reach the cfg intact", () => {
  const { dir, matrix } = matrixFixture([
    "spec a/One.tla",
    "check INVARIANTS TypeOK INITIAL NextReturns Inv_TYPE 1Inv",
    "run n=1 | N=1 Flag=TRUE Ids={NEXT_ID,Initial} Tag=\"a'b\" Note=\"x(y)*z\" Mode=Mode",
  ], [
    'for last; do :; done',
    'cat "$(dirname "$last")/MC.cfg" >> "$TASK_TRACE"',
    'echo "Model checking completed. No error has been found."',
  ].join("\n"));
  const result = matrix();
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.equal(readFileSync(join(dir, "calls"), "utf8").trimEnd(),
    'CONSTANTS\n  N = 1\n  Flag = TRUE\n  Ids = {NEXT_ID,Initial}\n  Tag = "a\'b"\n  Note = "x(y)*z"\n  Mode = Mode\n'
    + "SPECIFICATION Spec\nINVARIANTS TypeOK INITIAL NextReturns Inv_TYPE 1Inv");
});

test("a cfg keyword as a whole value, a whole set element or in a string, and a reach operator named like one, reach the engine", () => {
  const { dir, matrix } = reachFixture([
    "spec a/One.tla",
    "reach INIT | n=1",
    'run n=1 | N=1 Mode=INIT Kinds={TYPE,{VIEW},CONSTANTS} Tag="INVARIANT" Note="a,PROPERTIES"',
  ], 'for last; do :; done\ncat "$(dirname "$last")/MC.cfg" "$last" >> "$TASK_TRACE"\n' + reachJava);
  const result = matrix();
  assert.equal(result.status, 0, result.stdout + result.stderr);
  includes(untimed(result.stdout), "PASS One n=1 4 distinct states found in <t>s\n");
  includes(result.stdout, "PASS One reach INIT n=1: shortest trace 2 states (1 transitions)\n");
  const calls = readFileSync(join(dir, "calls"), "utf8");
  includes(calls, 'CONSTANTS\n  N = 1\n  Mode = INIT\n  Kinds = {TYPE,{VIEW},CONSTANTS}\n  Tag = "INVARIANT"\n  Note = "a,PROPERTIES"\nSPECIFICATION Spec\n');
  assert.match(calls, /^Reach[a-f0-9]+Negated == ~INIT$/m);
});

test("the matrix runner strips trailing spaces and tabs before | in run labels", () => {
  const { matrix } = matrixFixture([
    "run before-spec   \t | N=1",
    "spec a/One.tla",
    "run small-case     | N=1",
    "run multi  word\t  | N=2",
  ]);
  const result = matrix();
  assert.equal(result.status, 1);
  includes(result.stdout, "FAIL run 'before-spec' before any spec line\n");
  includes(untimed(result.stdout), "PASS One small-case 4 distinct states found in <t>s\n");
  includes(untimed(result.stdout), "PASS One multi  word 4 distinct states found in <t>s\n");
  const filtered = matrix(["small-case"]);
  assert.equal(untimed(filtered.stdout), "ENGINE TLC 2.19 (custom JAR)\nFAIL run 'before-spec' before any spec line\nPASS One small-case 4 distinct states found in <t>s\nSUMMARY 1 of 1 runs passed, 4 distinct states in total\n");
});

test("invalid TLC_TIMEOUT settings are reported as unavailable without starting TLC", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\nrun n=1 | N=1\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  for (const value of ["0", "-5", "abc", "4294967296"]) {
    const result = run(dir, "tlc-matrix.sh", [join(dir, "One.matrix")], {
      JAVA: fakeTlc(dir, 'echo started >> "$TASK_TRACE"'),
      TLC_JAR: join(dir, "tools.jar"),
      TLC_TIMEOUT: value,
    });
    assert.equal(result.status, 3, value);
    assert.ok(result.stdout.startsWith("UNAVAILABLE "), result.stdout);
    includes(result.stdout, "TLC_TIMEOUT");
  }
  assert.equal(existsSync(join(dir, "calls")), false);
});

test("the matrix runner deletes each run directory as soon as the run finishes", () => {
  const dir = fixture();
  const customTmp = join(dir, "work-tmp");
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\nrun first | N=1\nrun second | N=2\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const java = fakeTlc(dir, [
    'for last; do :; done',
    'run_dir=$(dirname "$last")',
    'work_dir=$(dirname "$run_dir")',
    'mkdir -p "$run_dir/states"',
    'echo state-data > "$run_dir/states/mock.fp"',
    'ls -1 "$work_dir" | wc -l | tr -d " " >> "$TASK_TRACE"',
    'echo "Model checking completed. No error has been found."',
    'echo "4 distinct states found"',
  ].join("\n"));
  const result = run(dir, "tlc-matrix.sh", [join(dir, "One.matrix")], {
    JAVA: java,
    TLC_JAR: join(dir, "tools.jar"),
    TMPDIR: customTmp,
    FORMAL_MIN_FREE_GIB: "0",
  });
  assert.equal(result.status, 0, result.stdout + result.stderr);
  // Each run sees only its own single run.* dir because the prior run.* was deleted.
  assert.equal(readFileSync(join(dir, "calls"), "utf8"), "1\n1\n");
  assert.deepEqual(readdirSync(customTmp), []);
});

test("timed-out TLC runs terminate their child process and report ordinary failure or incomplete reach", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\nreach Full | n=1\nrun n=1 | N=1\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const pidFile = join(dir, "child.pid");
  const java = fakeTlc(dir, [
    'echo "Progress(1) at 2026-11-18 00:00:01: 100 states generated"',
    'echo "$$" > "$TASK_PID_FILE"',
    'exec sleep 30',
  ].join("\n"));
  const result = run(dir, "tlc-matrix.sh", [join(dir, "One.matrix")], {
    JAVA: java,
    TLC_JAR: join(dir, "tools.jar"),
    TLC_TIMEOUT: "1s",
    TASK_PID_FILE: pidFile,
  });
  assert.equal(result.status, 1);
  assert.match(result.stdout, /^FAIL One n=1 in \d+\.\ds: TLC timed out after 1s; set TLC_TIMEOUT to change the limit$/m);
  includes(result.stdout, "Progress(1)");
  includes(result.stdout, "FAIL One reach Full n=1: TLC did not complete the reach check");
  excludes(result.stdout, "the model never reaches this state");
  const pid = Number(readFileSync(pidFile, "utf8").trim());
  assertProcessStopped(pid);
});

test("long TLC runs forward elapsed time and Progress updates to stderr without changing stdout parsing", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\nrun n=1 | N=1\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const java = fakeTlc(dir, [
    'echo "Progress(42) at 2026-11-18 00:00:01: 1,000 states generated, 500 distinct states found, 100 states left on queue."',
    'sleep 0.25',
    'echo "Model checking completed. No error has been found."',
    'echo "500 distinct states found"',
  ].join("\n"));
  const script = [
    "import sys",
    `sys.path.insert(0, ${JSON.stringify(scripts)})`,
    "import tlc",
    "tlc.PROGRESS_DELAY = 0.05",
    "tlc.PROGRESS_INTERVAL = 0.05",
    `sys.argv = ['tlc.py', ${JSON.stringify(join(dir, "One.matrix"))}]`,
    "sys.exit(tlc.main())",
  ].join("; ");
  const options = {
    cwd: root,
    encoding: "utf8",
    env: { ...process.env, JAVA: java, TLC_JAR: join(dir, "tools.jar") },
  };
  const result = spawnSync("python3", ["-B", "-c", script], options);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(untimed(result.stdout), "ENGINE TLC 2.19 (custom JAR)\nPASS One n=1 500 distinct states found in <t>s\nPASS One actions: every action TLC lists fired in some run\nSUMMARY 1 of 1 runs passed, 500 distinct states in total\n");
  assert.match(result.stderr, /\[tlc\] One n=1: \d+s elapsed: Progress\(42\)/);
  const silent = spawnSync("sh", ["-c", 'exec python3 -B -c "$1" 2>&-', "sh", script], options);
  assert.equal(silent.status, 0, silent.stdout);
  assert.equal(untimed(silent.stdout), untimed(result.stdout));

  const disconnected = disconnectProgress(script, options);
  assert.match(disconnected.stderr, /\[tlc\] One n=1: \d+s elapsed/);
  assert.equal(disconnected.status, 0, disconnected.stdout);
  assert.equal(untimed(disconnected.stdout), untimed(result.stdout));
});

function runTlcRunner(dir, javaBody, matrixLines, extraEnv = {}, keepResults = true) {
  writeFileSync(join(dir, "checks.matrix"), matrixLines.join("\n") + "\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const java = fakeTlc(dir, javaBody);
  const script = [
    "import dataclasses, json, sys, tempfile",
    "from pathlib import Path",
    `sys.path.insert(0, ${JSON.stringify(scripts)})`,
    "import storage, tlc",
    "keep = sys.argv[1] == 'keep'",
    "if not keep:",
    "    def parse(lines):",
    "        raise AssertionError('tlc_trace.parse ran without a report')",
    "    tlc.tlc_trace.parse = parse",
    "checker = tlc.Tlc()",
    "rendered = []",
    "with tempfile.TemporaryDirectory(dir=storage.ensure_temp_root()) as work:",
    `    r = tlc.Runner(checker, Path(${JSON.stringify(dir)}), "", lambda res: rendered.extend(tlc.render(res)), Path(work), keep_results=keep)`,
    `    for task in tlc.MatrixPlan(${JSON.stringify(join(dir, "checks.matrix"))}):`,
    "        r.check(task)",
    "def encode(obj):",
    "    if isinstance(obj, tlc.Outcome):",
    "        return obj.value",
    "    raise TypeError(type(obj))",
    "results = None if r.results is None else [dataclasses.asdict(res) for res in r.results]",
    "payload = {'failed': r.failed, 'rendered': rendered, 'results': results, 'report_loaded': 'tlc_report' in sys.modules}",
    "print(json.dumps(payload, default=encode))",
  ].join("\n");
  const result = spawnSync("python3", ["-B", "-c", script, keepResults ? "keep" : "drop"], {
    cwd: root,
    encoding: "utf8",
    env: { ...process.env, JAVA: java, TLC_JAR: join(dir, "tools.jar"), ...extraEnv },
  });
  assert.equal(result.status, 0, result.stderr + result.stdout);
  return JSON.parse(result.stdout);
}

// A fake TLC whose reach checks find a witness and whose other runs violate an invariant.
const witnessOrViolation = [
  'for last; do :; done',
  'cfg="$(dirname "$last")/MC.cfg"',
  'if grep -q "^INVARIANT Reach" "$cfg"; then',
  '  name=$(sed -n "s/^INVARIANT //p" "$cfg")',
  `  sed "s/ReachNegated/$name/g" ${JSON.stringify(join(logs, "tlc-reach.log"))}`,
  'else',
  `  cat ${JSON.stringify(join(logs, "tlc-invariant.log"))}`,
  'fi',
  'exit 12',
].join("\n");

test("tlc.Runner without keep_results keeps no results, parses no trace and does not load the report module", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  const matrix = ["spec One.tla", "check INVARIANTS Small", "reach Full | bad", "run bad | N=2"];
  const kept = runTlcRunner(dir, witnessOrViolation, matrix);
  const dropped = runTlcRunner(dir, witnessOrViolation, matrix, {}, false);
  assert.equal(dropped.results, null);
  assert.equal(dropped.report_loaded, false);
  assert.equal(dropped.failed, true);
  assert.deepEqual(dropped.rendered, kept.rendered);
  includes(dropped.rendered.join("\n"), "--- state 1: Initial predicate");
  assert.deepEqual(kept.results.map((result) => [result.outcome, result.trace.steps.length]), [["fail", 4], ["witness", 2]]);
});

test("tlc.main without TLC_HTML_REPORT parses no trace and does not load the report module", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\ncheck INVARIANTS Small\nreach Full | bad\nrun bad | N=2\n");
  writeFileSync(join(dir, "tools.jar"), "user supplied");
  const java = fakeTlc(dir, witnessOrViolation);
  const script = [
    "import sys",
    `sys.path.insert(0, ${JSON.stringify(scripts)})`,
    "import tlc",
    "def parse(lines):",
    "    raise AssertionError('tlc_trace.parse ran without a report')",
    "tlc.tlc_trace.parse = parse",
    "sys.argv = ['tlc.py', sys.argv[1]]",
    "status = tlc.main()",
    "print('STATUS', status, 'tlc_report' in sys.modules)",
  ].join("\n");
  const result = spawnSync("python3", ["-B", "-c", script, join(dir, "One.matrix")], {
    cwd: root,
    encoding: "utf8",
    env: { ...process.env, JAVA: java, TLC_JAR: join(dir, "tools.jar") },
  });
  assert.equal(result.status, 0, result.stderr);
  includes(untimed(result.stdout), "FAIL One bad in <t>s: Error: Invariant");
  includes(result.stdout, "PASS One reach Full bad: shortest trace 2 states (1 transitions)");
  includes(result.stdout, "--- state 1: Initial predicate");
  assert.match(result.stdout, /\nSTATUS 1 False\n$/);
});

test("tlc.Runner captures constants, checks, duration_s, and traces across PASS, FAIL (invariant and liveness), and MISSING", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  const java = [
    'for last; do :; done',
    'cfg="$(dirname "$last")/MC.cfg"',
    'if grep -q "N = 1" "$cfg"; then',
    '  echo "Model checking completed. No error has been found."',
    '  echo "4 distinct states found"',
    'elif grep -q "N = 2" "$cfg"; then',
    `  cat ${JSON.stringify(join(logs, "tlc-invariant.log"))}`,
    '  exit 12',
    'else',
    `  cat ${JSON.stringify(join(logs, "tlc-liveness.log"))}`,
    '  exit 12',
    'fi',
  ].join("\n");
  const out = runTlcRunner(dir, java, [
    "spec One.tla",
    "check INVARIANTS Small",
    "run ok |   N=1  ",
    "check PROPERTIES Live",
    "run inv | N=2",
    "run live | N=3",
    "spec Gone.tla",
    "check INVARIANTS MissingCheck",
    "run gone | N=4",
  ]);
  assert.equal(out.failed, true);
  assert.equal(out.results.length, 4);

  const [passRes, invRes, liveRes, missingRes] = out.results;
  assert.equal(passRes.outcome, "pass");
  assert.equal(passRes.constants, "N=1");
  assert.deepEqual(passRes.checks, ["INVARIANTS Small"]);
  assert.ok(passRes.duration_s >= 0);
  assert.equal(passRes.trace, null);

  assert.equal(invRes.outcome, "fail");
  assert.equal(invRes.constants, "N=2");
  assert.deepEqual(invRes.checks, ["INVARIANTS Small", "PROPERTIES Live"]);
  assert.ok(invRes.duration_s >= 0);
  assert.equal(invRes.trace.steps.length, 4);
  assert.equal(invRes.trace.lasso, null);

  assert.equal(liveRes.outcome, "fail");
  assert.equal(liveRes.constants, "N=3");
  assert.deepEqual(liveRes.checks, ["INVARIANTS Small", "PROPERTIES Live"]);
  assert.ok(liveRes.duration_s >= 0);
  assert.equal(liveRes.trace.steps.length, 3);
  assert.deepEqual(liveRes.trace.lasso, { target: 1, action: "Wrap" });

  assert.equal(missingRes.outcome, "missing");
  assert.equal(missingRes.constants, "N=4");
  assert.deepEqual(missingRes.checks, ["INVARIANTS MissingCheck"]);
  assert.equal(missingRes.duration_s, 0);
  assert.equal(missingRes.trace, null);

  assert.ok(out.rendered.includes("PASS One ok 4 distinct states found"));
  assert.ok(out.rendered.includes("FAIL One inv: Error: Invariant Small is violated."));
  assert.ok(out.rendered.includes("FAIL One live: Error: Temporal properties were violated."));
  assert.ok(out.rendered.includes("FAIL Gone gone: spec Gone.tla not found"));
});

test("tlc.Runner captures traces and metadata for multi-state and initial-state reach witnesses", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  const java = [
    'for last; do :; done',
    'cfg="$(dirname "$last")/MC.cfg"',
    'if grep -q "^INVARIANT Reach" "$cfg"; then',
    '  name=$(sed -n "s/^INVARIANT //p" "$cfg")',
    '  if grep -q "N = 1" "$cfg"; then',
    `    sed "s/ReachNegated/$name/g" ${JSON.stringify(join(logs, "tlc-reach.log"))}`,
    '  else',
    `    sed "s/ReachNegated/$name/g" ${JSON.stringify(join(logs, "tlc-reach-initial.log"))}`,
    '  fi',
    '  exit 12',
    'fi',
    'echo "Model checking completed. No error has been found."',
    'echo "4 distinct states found"',
  ].join("\n");
  const out = runTlcRunner(dir, java, [
    "spec One.tla",
    "reach Multi | multi",
    "reach Init | init",
    "run multi | N=1",
    "run init | N=2",
  ]);
  assert.equal(out.failed, false);
  assert.equal(out.results.length, 4);
  const multiWitness = out.results[2];
  const initWitness = out.results[3];
  assert.equal(multiWitness.outcome, "witness");
  assert.equal(multiWitness.constants, "N=1");
  assert.deepEqual(multiWitness.checks, []);
  assert.ok(multiWitness.duration_s >= 0);
  assert.equal(multiWitness.trace.steps.length, 2);
  assert.equal(multiWitness.trace.steps[1].action, "Claim");

  assert.equal(initWitness.outcome, "witness");
  assert.equal(initWitness.constants, "N=2");
  assert.deepEqual(initWitness.checks, []);
  assert.ok(initWitness.duration_s >= 0);
  assert.equal(initWitness.trace.steps.length, 1);
  assert.equal(initWitness.trace.steps[0].action, "Initial predicate");
  assert.deepEqual(initWitness.trace.steps[0].values, [["consumed", "0"], ["next", "0"]]);

  assert.ok(out.rendered.includes("PASS One reach Multi multi: shortest trace 2 states (1 transitions)"));
  assert.ok(out.rendered.includes("PASS One reach Init init: shortest trace 1 states (0 transitions)"));
});

test("invalid TLC_ENGINE values exit 3 with UNAVAILABLE across setup, matrix, and mutate before report checks", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\nStep == x + 1\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\ncheck INVARIANTS Small\nrun n=1 | N=1\n");
  writeFileSync(join(dir, "One.mutations"), "mutation m\ndetects Small\n- x + 1\n+ x\n");
  for (const [script, args] of [
    ["setup.sh", ["tla"]],
    ["tlc-matrix.sh", [join(dir, "One.matrix")]],
    ["mutate.py", [join(dir, "One.mutations")]],
  ]) {
    const res = run(dir, script, args, {
      TLC_ENGINE: "bogus\nengine",
      TLC_HTML_REPORT: join(dir, "missing", "report.html"),
    });
    assert.equal(res.status, 3, res.stdout + res.stderr);
    assert.equal(res.stdout, "UNAVAILABLE TLC_ENGINE='bogus\\nengine' is not supported; use 'tlc' or 'everystate'\n");
    excludes(res.stdout, "TLC_HTML_REPORT");
  }
});

test("everystate readiness checks version floor without requiring Java or tla2tools.jar", () => {
  const dir = fixture();
  const missing = run(dir, "setup.sh", ["tla"], {
    TLC_ENGINE: "everystate",
    EVERYSTATE: join(dir, "no-such-everystate"),
    JAVA: join(dir, "no-such-java"),
    TLC_CACHE: join(dir, "empty-cache"),
  });
  assert.equal(missing.status, 3);
  includes(missing.stdout, "UNAVAILABLE ");
  includes(missing.stdout, "cannot run");

  const failing = run(dir, "setup.sh", ["tla"], {
    TLC_ENGINE: "everystate",
    EVERYSTATE: command(dir, "bad-exit", 'echo "boom" >&2; exit 2'),
    JAVA: join(dir, "no-such-java"),
  });
  assert.equal(failing.status, 3);
  includes(failing.stdout, "UNAVAILABLE ");
  includes(failing.stdout, "--version failed");
  includes(failing.stdout, "boom");

  const garbage = run(dir, "setup.sh", ["tla"], {
    TLC_ENGINE: "everystate",
    EVERYSTATE: command(dir, "not-everystate", 'echo "something else 1.0"'),
    JAVA: join(dir, "no-such-java"),
  });
  assert.equal(garbage.status, 3);
  includes(garbage.stdout, "did not report an everystate version");

  const old = run(dir, "setup.sh", ["tla"], {
    TLC_ENGINE: "everystate",
    EVERYSTATE: command(dir, "old-es", 'echo "everystate 0.4.5"'),
    JAVA: join(dir, "no-such-java"),
  });
  assert.equal(old.status, 3);
  includes(old.stdout, "is everystate 0.4.5, want 0.4.6 or later");

  const ok = run(dir, "setup.sh", ["tla"], {
    TLC_ENGINE: "everystate",
    EVERYSTATE: fakeEverystate(dir, 'echo run >> "$TASK_TRACE"', "0.4.6"),
    JAVA: join(dir, "no-such-java"),
    TLC_CACHE: join(dir, "empty-cache"),
  });
  assert.equal(ok.status, 0, ok.stdout + ok.stderr);
  includes(ok.stdout, `READY everystate 0.4.6 ${join(dir, "bin", "everystate")}`);
  // everystate opens no port, so its setup checks no model.
  assert.equal(existsSync(join(dir, "calls")), false);

  const newer = run(dir, "setup.sh", ["tla"], {
    TLC_ENGINE: "everystate",
    EVERYSTATE: command(dir, "es-newer", 'echo "everystate 0.5.0"'),
    JAVA: join(dir, "no-such-java"),
    TLC_CACHE: join(dir, "empty-cache"),
  });
  assert.equal(newer.status, 0, newer.stdout + newer.stderr);
  includes(newer.stdout, `READY everystate 0.5.0 ${join(dir, "bin", "es-newer")}`);
});

test("TLC_ENGINE=everystate runs native CLI with -lncheck final, no Java/JAR, and engine provenance in SUMMARY", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "One.matrix"), [
    "spec One.tla",
    "check INVARIANTS Small",
    "reach Full | n=1",
    "run n=1 | N=1",
  ].join("\n") + "\n");
  const es = fakeEverystate(dir, [
    'printf "%s\\n" "$*" >> "$TASK_TRACE"',
    'for last; do :; done',
    'run_dir=$(dirname "$last")',
    '[ ! -d "$run_dir/java" ] || { echo "unexpected java tmpdir" >&2; exit 99; }',
    'if grep -q "^INVARIANT Reach" "$run_dir/MC.cfg"; then',
    '  name=$(sed -n "s/^INVARIANT //p" "$run_dir/MC.cfg")',
    `  sed "s/ReachNegated/$name/g" ${JSON.stringify(join(logs, "tlc-reach.log"))}`,
    '  exit 12',
    'fi',
    'echo "Model checking completed. No error has been found."',
    'echo "12 states generated, 7 distinct states found, 0 states left on queue."',
  ].join("\n"));
  const res = run(dir, "tlc-matrix.sh", [join(dir, "One.matrix")], {
    TLC_ENGINE: "everystate",
    EVERYSTATE: es,
    JAVA: join(dir, "no-such-java"),
    TLC_CACHE: join(dir, "empty-cache"),
    TLC_WORKERS: "3",
  });
  assert.equal(res.status, 0, res.stdout + res.stderr);
  includes(res.stdout, "PASS One n=1 7 distinct states found");
  includes(res.stdout, "PASS One reach Full n=1: shortest trace 2 states (1 transitions)");
  includes(res.stdout, "SUMMARY 1 of 1 runs passed, 1 of 1 reach checks passed, 7 distinct states in total (everystate 0.4.6)");
  const calls = readFileSync(join(dir, "calls"), "utf8").trim().split("\n");
  assert.equal(calls.length, 2);
  includes(calls[0], "-workers 3");
  includes(calls[0], "-lncheck final");
  excludes(calls[0], "-deadlock");
  excludes(calls[0], "-cp");
  excludes(calls[0], "-metadir");
  excludes(calls[0], "-cleanup");
  includes(calls[1], "-workers 1");
  includes(calls[1], "-deadlock");
  includes(calls[1], "-lncheck final");
});

test("everystate timeouts stop the binary, report everystate in messages, and forward progress with [everystate]", () => {
  const dir = fixture();
  writeFileSync(join(dir, "One.tla"), "---- MODULE One ----\n====\n");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\nreach Full | n=1\nrun n=1 | N=1\n");
  const pidFile = join(dir, "child.pid");
  const es = fakeEverystate(dir, [
    'echo "Progress(5) at 2026-12-01 00:00:01: 200 states generated"',
    'echo "$$" > "$TASK_PID_FILE"',
    'exec sleep 30',
  ].join("\n"));
  const timedOut = run(dir, "tlc-matrix.sh", [join(dir, "One.matrix")], {
    TLC_ENGINE: "everystate",
    EVERYSTATE: es,
    JAVA: join(dir, "no-such-java"),
    TLC_TIMEOUT: "1s",
    TASK_PID_FILE: pidFile,
  });
  assert.equal(timedOut.status, 1);
  includes(untimed(timedOut.stdout), "FAIL One n=1 in <t>s: everystate timed out after 1s; set TLC_TIMEOUT to change the limit");
  includes(timedOut.stdout, "FAIL One reach Full n=1: everystate did not complete the reach check");
  const pid = Number(readFileSync(pidFile, "utf8").trim());
  assertProcessStopped(pid);

  const progressEs = fakeEverystate(dir, [
    'echo "Progress(9) at 2026-12-01 00:00:01: 400 states generated, 200 distinct states found, 10 states left on queue."',
    'sleep 0.25',
    'echo "Model checking completed. No error has been found."',
    'echo "400 states generated, 200 distinct states found, 0 states left on queue."',
  ].join("\n"));
  const script = [
    "import sys",
    `sys.path.insert(0, ${JSON.stringify(scripts)})`,
    "import tlc",
    "tlc.PROGRESS_DELAY = 0.05",
    "tlc.PROGRESS_INTERVAL = 0.05",
    `sys.argv = ['tlc.py', ${JSON.stringify(join(dir, "One.matrix"))}]`,
    "sys.exit(tlc.main())",
  ].join("; ");
  writeFileSync(join(dir, "One.matrix"), "spec One.tla\nrun n=1 | N=1\n");
  const streamed = spawnSync("python3", ["-B", "-c", script], {
    cwd: root,
    encoding: "utf8",
    env: { ...process.env, TLC_ENGINE: "everystate", EVERYSTATE: progressEs, JAVA: join(dir, "no-such-java") },
  });
  assert.equal(streamed.status, 0, streamed.stderr + streamed.stdout);
  assert.equal(untimed(streamed.stdout), "ENGINE everystate 0.4.6\nPASS One n=1 200 distinct states found in <t>s\nPASS One actions: every action everystate lists fired in some run\nSUMMARY 1 of 1 runs passed, 200 distinct states in total (everystate 0.4.6)\n");
  assert.match(streamed.stderr, /\[everystate\] One n=1: \d+s elapsed: Progress\(9\)/);
});

test("tlc.violation accepts both TLC 2.19 and named temporal violation lines", () => {
  const script = [
    "import json, sys",
    `sys.path.insert(0, ${JSON.stringify(scripts)})`,
    "import tlc",
    "cases = [",
    "  'Error: Temporal properties were violated.',",
    "  'Error: Temporal property Live was violated.',",
    "  'Error: Temporal properties Live, Fair were violated.',",
    "  'Error: Temporal property was violated.',",
    "]",
    "print(json.dumps([None if v is None else v.kind for v in (tlc.violation(c) for c in cases)]))",
  ].join("\n");
  const result = spawnSync("python3", ["-B", "-c", script], { cwd: root, encoding: "utf8" });
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(JSON.parse(result.stdout), ["Temporal", "Temporal", "Temporal", null]);
});
