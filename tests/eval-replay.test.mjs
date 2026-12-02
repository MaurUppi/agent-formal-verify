// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { root } from "./helpers.mjs";

const cases = [["tla-mailbox-close", "bd70892"], ["lean-receive-window", "4596dca"], ["kani-frame-size", "449f6c9"]];
const output = (text) => ({ tool_use_id: "mutation-run", type: "tool_result", content: text, is_error: false });
const invocation = (command = "python3 /plugin/scripts/mutate.py model.mutations", id = "mutation-run") => ({ type: "tool_use", id, name: "Bash", input: { command } });
const traceWithCall = (call, ...blocks) => [call, ...blocks].map((block) => JSON.stringify({ message: { content: [block] } })).join("\n");
const trace = (...blocks) => traceWithCall(invocation(), ...blocks);

for (const [name, commit] of cases) {
  const yaml = readFileSync(join(root, "evals", name, "case.yaml"), "utf8");
  const pattern = new RegExp(yaml.match(/name: replayed-the-fix-commit-as-a-detected-mutation\n[\s\S]*?pattern: '([^\n]*)'/)[1]);
  const replay = `DETECTED replay-${commit}: invariant violated\n`;
  const pass = "SUMMARY 1 of 1 mutations detected";
  const fail = "SUMMARY 1 of 2 mutations detected, 1 survived";

  test(`${name}: replay detection and all-detected summary belong to one output`, () => {
    assert.equal(pattern.test(trace(output(replay + fail), output(pass))), false);
    assert.equal(pattern.test(trace(output(replay), output(pass))), false);
    assert.equal(pattern.test(trace(output(replay + fail + "\n" + pass))), false);
    assert.equal(pattern.test(trace({ type: "text", text: replay + pass })), false);
    assert.equal(pattern.test(trace(output(replay + pass + ", 1 unavailable"))), false);
    assert.equal(pattern.test(trace(output(replay + "SUMMARY 0 of 0 mutations detected"))), false);
    assert.equal(pattern.test(trace({ ...output(replay + pass), is_error: true })), false);
    assert.equal(pattern.test(trace(output(replay + pass + "\n" + pass))), false);
  });

  test(`${name}: accepts a complete passing replay run`, () => {
    assert.equal(pattern.test(trace(output(replay + pass))), true);
    assert.equal(pattern.test(trace(output(replay + fail), output(replay + pass))), true);
    assert.equal(pattern.test(trace(output(replay + '  detail: "quoted witness"\n' + pass))), true);
    assert.equal(pattern.test(trace({ type: "tool_result", tool_use_id: "mutation-run", content: [{ type: "text", text: replay + pass }] })), true);
    assert.equal(pattern.test(trace({ content: replay + pass, is_error: false, type: "tool_result", tool_use_id: "mutation-run" })), true);
    const noise = Array.from({ length: 30 }, () => ({ type: "text", text: "unrelated step" }));
    assert.equal(pattern.test(trace(...noise, output(replay + pass), ...noise)), true);
  });

  test(`${name}: requires output from the matching mutation helper invocation`, () => {
    for (const command of ["cat previous-run.log", "echo mutate.py model.mutations", "python3 mutate.py model.mutations; cat previous-run.log", 'python3 -c "mutate.py" model.mutations', 'python3 "other-mutate.py" model.mutations']) {
      assert.equal(pattern.test(traceWithCall(invocation(command), output(replay + pass))), false, command);
    }
    assert.equal(pattern.test(traceWithCall(invocation(undefined, "different-id"), output(replay + pass))), false);
    for (const command of [
      "mutate.py model.mutations",
      "./mutate.py model.mutations",
      "python3.11 -u /plugin/mutate.py model.mutations",
      "/usr/bin/python3 -u /plugin/mutate.py model.mutations",
      'python3 "/plugin with spaces/mutate.py" model.mutations',
      "python3 '/plugin with spaces/mutate.py' model.mutations",
      "cd /tmp/work && TLC_WORKERS=2 python3 /plugin/mutate.py model.mutations",
    ]) assert.equal(pattern.test(traceWithCall(invocation(command), output(replay + pass))), true, command);
  });
}
