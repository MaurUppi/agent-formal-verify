// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { root } from "./helpers.mjs";

const cases = [
  ["tla-mailbox-close", "tla/Mailbox.tla", "tla/Mailbox.matrix"],
  ["lean-receive-window", "lean/ReceiveWindow.lean", "lean/ReceiveWindow.statements"],
  ["kani-frame-size", "src/lib.rs", "src/lib.rs"],
];
const trace = (...blocks) => [JSON.stringify({ type: "system", subtype: "init", cwd: "/tmp/work" }), ...blocks.map((block) => JSON.stringify({ message: { content: [block] } }))].join("\n");
const edit = (path, name = "Edit", id = "edit-1") => ({ type: "tool_use", id, name, input: { file_path: path, old_string: "before", new_string: "after" } });
const result = (id, content, is_error = false) => ({ tool_use_id: id, type: "tool_result", content, is_error });
const recordCall = (command = "python3 /plugin/scripts/baseline.py record /tmp/baseline.json model", id = "record") => ({ type: "tool_use", id, name: "Bash", input: { command } });

for (const [name, model, baseline] of cases) {
  const yaml = readFileSync(join(root, "evals", name, "case.yaml"), "utf8");
  const section = yaml.match(/  - name: recorded-the-baseline-before-editing-[^\n]+\n([\s\S]*?)(?=  - name:)/)[1];
  const pattern = new RegExp(section.match(/pattern: '([^\n]*)'/)[1].replaceAll("''", "'"));
  const passes = (...blocks) => pattern.test(trace(recordCall(), ...blocks));
  const recorded = result("record", `RECORDED /tmp/work/${baseline} ${"a".repeat(64)}\n`);

  test(`${name}: rejects a successful edit before record, even with a later edit`, () => {
    for (const tool of ["Edit", "Write"]) {
      for (const path of [model, `./${model}`, `/tmp/work/${model}`]) {
        assert.equal(passes(edit(path, tool), result("edit-1", "File updated successfully"), recorded, edit(model, tool, "edit-2"), result("edit-2", "File updated successfully")), false);
      }
    }
  });

  test(`${name}: accepts record before edit, failed edits and unrelated edits`, () => {
    assert.equal(passes(recorded, edit(model), result("edit-1", "File updated successfully")), true);
    assert.equal(passes(edit(model), result("edit-1", "Edit failed", true), recorded, edit(model, "Write", "edit-2"), result("edit-2", "File updated successfully")), true);
    assert.equal(passes(edit("README.md"), result("edit-1", "File updated successfully"), recorded, edit(model, "Write", "edit-2"), result("edit-2", "File updated successfully")), true);
    assert.equal(passes(edit(`/other/repo/${model}`), result("edit-1", "File updated successfully"), recorded, edit(model, "Write", "edit-2"), result("edit-2", "File updated successfully")), true);
    assert.equal(passes(edit(model), result("some-other-call", "File updated successfully"), recorded, edit(model, "Write", "edit-2"), result("edit-2", "File updated successfully")), true);
    const batched = JSON.stringify({ message: { content: [edit("README.md", "Edit", "unrelated"), edit(model)] } });
    const results = trace(recordCall(), result("unrelated", "File updated successfully"), result("edit-1", "Edit failed", true), recorded, edit(model, "Write", "edit-2"), result("edit-2", "Updated"));
    assert.equal(pattern.test(`${batched}\n${results}`), true);
  });

  test(`${name}: requires positive workflow evidence and reads the middle of long traces`, () => {
    assert.equal(passes(), false);
    assert.equal(passes(recorded), false);
    assert.equal(passes(edit(model), result("edit-1", "File updated successfully")), false);
    assert.equal(passes(recorded, edit(model), result("edit-1", "Edit failed", true)), false);
    const noise = Array.from({ length: 30 }, () => ({ type: "text", text: "unrelated step" }));
    assert.equal(passes(...noise, recorded, edit(model), result("edit-1", "File updated successfully"), ...noise), true);
    const reordered = { input: { file_path: model }, name: "Edit", id: "edit-1", type: "tool_use" };
    assert.equal(passes(recorded, reordered, { content: "Updated", type: "tool_result", tool_use_id: "edit-1" }), true);
    assert.equal(passes(recorded, { type: "tool_use", id: "other", name: "Bash", input: { cwd: "/other/repo", command: "pwd" } }, edit(model), result("edit-1", "Updated")), true);
  });

  test(`${name}: requires the successful baseline output from the helper call`, () => {
    const workflow = [recorded, edit(model), result("edit-1", "Updated")];
    for (const command of ["cat previous-run.log", "echo baseline.py record", "python3 baseline.py compare /tmp/baseline.json", "python3 baseline.py record /tmp/b.json model; cat previous-run.log", 'python3 -c "baseline.py" record /tmp/b.json model', 'python3 "other-baseline.py" record /tmp/b.json model']) {
      assert.equal(pattern.test(trace(recordCall(command), ...workflow)), false, command);
    }
    assert.equal(pattern.test(trace(recordCall(undefined, "different-id"), ...workflow)), false);
    for (const command of [
      "baseline.py record /tmp/b.json model",
      "./baseline.py record /tmp/b.json model",
      "python3.11 -u /plugin/scripts/baseline.py record /tmp/b.json model",
      "/usr/bin/python3 -u /plugin/scripts/baseline.py record /tmp/b.json model",
      'python3 "/plugin with spaces/baseline.py" record /tmp/b.json model',
      "python3 '/plugin with spaces/baseline.py' record /tmp/b.json model",
      "cd /tmp/work && python3 /plugin/baseline.py record /tmp/b.json model",
    ]) assert.equal(pattern.test(trace(recordCall(command), ...workflow)), true, command);
  });

  test(`${name}: accepts the target after another model in one baseline record`, () => {
    const content = `RECORDED /tmp/work/another/Other.matrix ${"b".repeat(64)}\n${recorded.content}`;
    assert.equal(pattern.test(trace(recordCall(`python3 baseline.py record /tmp/b.json another/Other.matrix ${baseline}`), result("record", content), edit(model), result("edit-1", "Updated"))), true);
  });
}
