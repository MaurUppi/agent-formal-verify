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
const event = (block) => {
  const role = block.type === "tool_result" ? "user" : "assistant";
  return JSON.stringify({ type: role, message: { role, content: [block] } });
};
const trace = (...blocks) => [JSON.stringify({ type: "system", subtype: "init", cwd: "/tmp/work" }), ...blocks.map(event)].join("\n");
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
    // Stream events can carry large quoted snippets and metadata. Run this test
    // with Bun too: the runner uses JavaScriptCore, not Node's V8.
    const longNoise = Array.from({ length: 150 }, () => ({ type: "text", text: JSON.stringify({ content: [recorded, edit(model)] }) + "noise ".repeat(500) }));
    assert.equal(passes(...longNoise, recorded, ...longNoise, edit(model), updated(), ...longNoise), true);
    assert.equal(passes(...longNoise, recorded, ...longNoise, edit(model), result("edit-1", "failed", true)), false);
  });

  test(`${name}: rejects a successful model edit before the record`, () => {
    for (const tool of ["Edit", "Write"]) {
      assert.equal(passes(edit(model, tool), updated(), recorded, edit(model, tool, "edit-2"), updated("edit-2")), false, tool);
    }
    assert.equal(passes(edit(model), result("edit-1", "Edit failed", true), recorded, edit(model, "Edit", "edit-2"), updated("edit-2")), true);
  });

  test(`${name}: retains every fixture edit surface`, () => {
    const surfaces = name === "tla-mailbox-close" ? [model, baseline] : [model];
    for (const surface of surfaces) {
      for (const tool of ["Edit", "Write"]) {
        for (const path of [surface, `./${surface}`, `/tmp/work/${surface}`]) {
          assert.equal(passes(recorded, edit(path, tool), updated()), true, `record then ${path}`);
          assert.equal(passes(edit(path, tool), updated(), recorded, edit(model, tool, "edit-2"), updated("edit-2")), false, `${path} before record result`);
          assert.equal(pattern.test(trace(edit(path, tool), updated(), recordCall, recorded, edit(model, tool, "edit-2"), updated("edit-2"))), false, `${path} before record call`);
          assert.equal(passes(edit(path, tool), result("edit-1", "failed", true), recorded, edit(model, tool, "edit-2"), updated("edit-2")), true, `failed ${path} before record`);
        }
      }
    }
  });

  test(`${name}: requires the record in a tool result and a model edit after it`, () => {
    assert.equal(passes(), false);
    assert.equal(passes(recorded), false);
    assert.equal(passes(edit(model), updated()), false);
    assert.equal(passes({ type: "text", text: recorded.content }, edit(model), updated()), false);
    assert.equal(passes(recorded, edit(model)), false);
    assert.equal(passes(recorded, edit(model), result("edit-1", "Edit failed", true)), false);
    assert.equal(passes(recorded, edit(model), updated("another-id")), false);
    assert.equal(passes({ ...recorded, is_error: true }, edit(model), updated()), false);
    assert.equal(passes({ ...recorded, tool_use_id: "another-id" }, edit(model), updated()), false);
  });

  test(`${name}: correlates the record with a direct helper invocation`, () => {
    for (const command of ["cat previous.log", "echo baseline.py record /tmp/b.json model", "python3 baseline.py record /tmp/b.json model; cat previous.log", 'python3 -c "baseline.py" record /tmp/b.json model']) {
      assert.equal(pattern.test(trace({ ...recordCall, input: { command } }, recorded, edit(model), updated())), false, command);
    }
    for (const command of ["baseline.py record /tmp/b.json model", "./baseline.py record /tmp/b.json model", "python3.11 -u /plugin/baseline.py record /tmp/b.json model", 'python3 "/plugin with spaces/baseline.py" record /tmp/b.json model', "cd /tmp/work && ENV=yes python3 '/plugin with spaces/baseline.py' record /tmp/b.json model"]) {
      assert.equal(pattern.test(trace({ ...recordCall, input: { command } }, recorded, edit(model), updated())), true, command);
    }
    assert.equal(passes({ ...recorded, content: [{ type: "text", text: recorded.content }] }, edit(model), updated()), true);
    assert.equal(passes({ content: recorded.content, is_error: false, type: "tool_result", tool_use_id: "record" }, edit(model), updated()), true);
    const retry = { ...recordCall, id: "retry" };
    assert.equal(passes(result("record", "Failed", true), retry, { ...recorded, tool_use_id: "retry" }, edit(model), updated()), true);
    assert.equal(passes(recorded, edit(model), updated(), retry, { ...recorded, tool_use_id: "retry" }), true);
  });

  test(`${name}: ignores quoted events and edits outside the fixture workspace`, () => {
    assert.equal(passes({ type: "text", text: JSON.stringify(recorded) }, edit(model), updated()), false);
    assert.equal(passes(recorded, { type: "text", text: JSON.stringify(edit(model)) }, updated()), false);
    assert.equal(passes(recorded, edit(`/other/${model}`), updated()), false);
    assert.equal(passes(edit(`/other/${model}`), updated(), recorded, edit(model, "Write", "edit-2"), updated("edit-2")), true);
    assert.equal(passes({ ...recorded, content: recorded.content.replace("/tmp/work/", "/other/") }, edit(model), updated()), false);
    assert.equal(pattern.test(trace({ ...recordCall, input: { command: "cat previous.log" } }, recorded, edit(model), updated(), { ...recordCall, id: "retry" }, { ...recorded, tool_use_id: "retry" }, edit(model, "Write", "edit-2"), updated("edit-2"))), false);
  });
}
