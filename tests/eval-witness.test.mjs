// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { root } from "./helpers.mjs";

test("the updated receive window retains at least the fixture's two checked witnesses", () => {
  const yaml = readFileSync(join(root, "evals", "lean-receive-window", "case.yaml"), "utf8");
  const section = yaml.split("  - name: witnesses-checked-after-the-update\n")[1];
  const pattern = new RegExp(section.match(/pattern: '([^\n]*)'/)[1]);
  const edit = { type: "tool_use", name: "Edit", input: { file_path: "lean/Model/ReceiveWindow.lean" } };
  for (const count of [0, 1, 2, 6, 10]) {
    const summary = `PASS lean: kernel replay passed, ${count} witnesses checked, 0 absent, 0 unavailable`;
    const result = { type: "tool_result", content: summary };
    const trace = [edit, result].map((event) => JSON.stringify({ message: { content: [event] } })).join("\n");
    assert.equal(pattern.test(trace), count >= 2, summary);
  }
});
