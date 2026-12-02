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
const trace = (...blocks) => blocks.map((block) => JSON.stringify({ message: { content: [block] } })).join("\n");
const edit = (path, name = "Edit", id = "edit-1") => ({ type: "tool_use", id, name, input: { file_path: path, old_string: "before", new_string: "after" } });
const result = (id, content, is_error = false) => ({ type: "tool_result", tool_use_id: id, content, is_error });

for (const [name, model, baseline] of cases) {
  const yaml = readFileSync(join(root, "evals", name, "case.yaml"), "utf8");
  const section = yaml.match(/  - name: (?:no-successful-file-edit-before-the-baseline|recorded-the-baseline-before-editing-[^\n]+)\n([\s\S]*?)(?=  - name:)/)[1];
  const pattern = new RegExp(section.match(/pattern: '([^\n]*)'/)[1].replaceAll("''", "'"));
  const passes = (...blocks) => pattern.test(trace(...blocks)) !== section.includes("match: not_contains");
  const recorded = result("record", `RECORDED ${baseline}`);

  test(`${name}: rejects a successful edit before record, even with a later edit`, () => {
    for (const tool of ["Edit", "Write"]) {
      for (const path of [model, `./${model}`, `/tmp/work/${model}`]) {
        assert.equal(passes(edit(path, tool), result("edit-1", "File updated successfully"), recorded, edit(model, tool, "edit-2")), false);
      }
    }
  });

  test(`${name}: accepts record before edit, failed edits and unrelated edits`, () => {
    assert.equal(passes(recorded, edit(model), result("edit-1", "File updated successfully")), true);
    assert.equal(passes(edit(model), result("edit-1", "Edit failed", true), recorded, edit(model, "Write", "edit-2")), true);
    assert.equal(passes(edit("README.md"), result("edit-1", "File updated successfully"), recorded, edit(model, "Write", "edit-2")), true);
    assert.equal(passes(edit(model), result("some-other-call", "File updated successfully"), recorded, edit(model, "Write", "edit-2")), true);
  });
}
