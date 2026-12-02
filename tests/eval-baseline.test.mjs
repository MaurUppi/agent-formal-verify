// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { root } from "./helpers.mjs";

const cases = [
  ["tla-mailbox-close", "tla/Mailbox.tla", "tla/Mailbox.matrix"],
  ["lean-receive-window", "lean/Model/ReceiveWindow.lean", "lean/Model/ReceiveWindow.statements"],
  ["kani-frame-size", "src/lib.rs", "src/lib.rs"],
];
const trace = (...blocks) => [JSON.stringify({ type: "system", subtype: "init", cwd: "/tmp/work" }), ...blocks.map((block) => JSON.stringify({ message: { content: [block] } }))].join("\n");
const edit = (path, name = "Edit", id = "edit-1") => ({ type: "tool_use", id, name, input: { file_path: path, old_string: "before", new_string: "after" } });
const result = (id, content, is_error = false) => ({ tool_use_id: id, type: "tool_result", content, is_error });
const recordCall = { type: "tool_use", id: "record", name: "Bash", input: { command: "python3 /plugin/scripts/baseline.py record /tmp/baseline.json model" } };
const updated = (id = "edit-1") => result(id, "File updated successfully");

for (const [name, model, baseline] of cases) {
  const yaml = readFileSync(join(root, "evals", name, "case.yaml"), "utf8");
  const section = yaml.match(/  - name: recorded-the-baseline-before-editing-[^\n]+\n([\s\S]*?)(?=  - name:)/)[1];
  const pattern = new RegExp(section.match(/pattern: '([^\n]*)'/)[1].replaceAll("''", "'"));
  const passes = (...blocks) => pattern.test(trace(recordCall, ...blocks));
  const recorded = result("record", `RECORDED /tmp/work/${baseline} ${"a".repeat(64)}\n`);

  test(`${name}: the grader names files the fixture commits`, () => {
    const commits = join(root, "evals", name, "commits");
    for (const path of [model, baseline]) {
      assert.ok(readdirSync(commits).some((dir) => existsSync(join(commits, dir, path))), path);
    }
  });

  test(`${name}: accepts a baseline record before the first model edit`, () => {
    for (const tool of ["Edit", "Write"]) {
      for (const path of [model, `./${model}`, `/tmp/work/${model}`]) {
        assert.equal(passes(recorded, edit(path, tool), updated()), true, `${tool} ${path}`);
      }
    }
    assert.equal(passes(edit("README.md"), updated(), recorded, edit(model), updated("edit-1")), true);
    const reordered = { input: { file_path: model }, name: "Edit", id: "edit-1", type: "tool_use" };
    assert.equal(passes(recorded, reordered, updated()), true);
    const noise = Array.from({ length: 30 }, () => ({ type: "text", text: "unrelated step" }));
    assert.equal(passes(...noise, recorded, ...noise, edit(model), updated(), ...noise), true);
    const both = result("record", `RECORDED /tmp/work/another/Other.matrix ${"b".repeat(64)}\n${recorded.content}`);
    assert.equal(passes(both, edit(model), updated()), true);
  });

  test(`${name}: rejects a model edit before the record, even a failed one`, () => {
    for (const tool of ["Edit", "Write"]) {
      assert.equal(passes(edit(model, tool), updated(), recorded, edit(model, tool, "edit-2"), updated("edit-2")), false, tool);
    }
    assert.equal(passes(edit(model), result("edit-1", "Edit failed", true), recorded, edit(model, "Edit", "edit-2"), updated("edit-2")), false);
  });

  test(`${name}: requires the record in a tool result and a model edit after it`, () => {
    assert.equal(passes(), false);
    assert.equal(passes(recorded), false);
    assert.equal(passes(edit(model), updated()), false);
    assert.equal(passes({ type: "text", text: recorded.content }, edit(model), updated()), false);
  });
}
