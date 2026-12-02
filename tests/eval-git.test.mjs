// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { chmodSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { afterEach, test } from "node:test";
import { fixture, removeFixtures, root } from "./helpers.mjs";

afterEach(removeFixtures);

function setup(homeName, xcodeName) {
  const dir = fixture();
  const home = join(dir, homeName);
  const xcode = join(dir, xcodeName);
  mkdirSync(home, { recursive: true });
  mkdirSync(join(xcode, "usr/bin"), { recursive: true });
  writeFileSync(join(xcode, "usr/bin/git"), '#!/bin/sh\nprintf "fixture git: %s\\n" "$@"\n', { mode: 0o755 });
  const env = { HOME: home, PATH: "/usr/bin:/bin", MOCK_XCODE: xcode };
  const provide = (status = 0) => spawnSync("/bin/bash", ["-c", 'uname() { printf "Darwin\\n"; }; xcode-select() { printf "%s\\n" "$MOCK_XCODE"; return "$MOCK_XCODE_STATUS"; }; source "$1"; provide_git', "bash", join(root, "evals/lib/fixture.sh")], { env: { ...env, MOCK_XCODE_STATUS: String(status) }, encoding: "utf8" });
  return { home, env, provide };
}

for (const [homeName, xcodeName] of [["home with spaces", "Xcode with spaces"], ["home$cache", "Xcode"], ["home", "Xcode$release"]]) {
  test(`eval Git preserves literal paths: ${homeName}, ${xcodeName}`, () => {
    const { home, env, provide } = setup(homeName, xcodeName);
    const result = provide();
    assert.equal(result.status, 0, result.stderr);
    const direct = spawnSync(join(home, ".local/bin/git"), ["--version"], { env, encoding: "utf8" });
    assert.equal(direct.status, 0, direct.stderr);
    assert.equal(direct.stdout, "fixture git: --version\n");
    // Bash can also read this simple zsh PATH assignment on non-macOS CI.
    const shell = spawnSync("/bin/bash", ["-c", 'source "$HOME/.zshenv"; command -v git; git log "argument with spaces"'], { env, encoding: "utf8" });
    assert.equal(shell.status, 0, shell.stderr);
    assert.equal(shell.stdout, `${home}/.local/bin/git\nfixture git: log\nfixture git: argument with spaces\n`);
  });
}

test("eval Git preparation preserves existing shell configuration", () => {
  const { home, provide } = setup("home", "Xcode");
  writeFileSync(join(home, ".zshenv"), "# existing configuration");
  const result = provide();
  assert.equal(result.status, 0, result.stderr);
  assert.ok(readFileSync(join(home, ".zshenv"), "utf8").startsWith("# existing configuration\n"));
  const first = readFileSync(join(home, ".zshenv"), "utf8");
  assert.equal(provide().status, 0);
  assert.equal(readFileSync(join(home, ".zshenv"), "utf8"), first);
});

test("eval Git preparation does not overwrite an existing executable", () => {
  const { home, provide } = setup("home", "Xcode");
  mkdirSync(join(home, ".local/bin"), { recursive: true });
  const path = join(home, ".local/bin/git");
  const bytes = Buffer.from([0, 255, 10, 42]);
  writeFileSync(path, bytes);
  const result = provide();
  assert.notEqual(result.status, 0);
  assert.deepEqual(readFileSync(path), bytes);
});

test("eval Git retry makes a complete but non-executable wrapper executable", () => {
  const { home, env, provide } = setup("home", "Xcode");
  assert.equal(provide().status, 0);
  const path = join(home, ".local/bin/git");
  chmodSync(path, 0o600);
  assert.equal(provide().status, 0);
  const result = spawnSync(path, ["--version"], { env, encoding: "utf8" });
  assert.equal(result.status, 0, result.error?.message || result.stderr);
  assert.equal(result.stdout, "fixture git: --version\n");
});

test("eval Git preparation fails when Xcode discovery fails", () => {
  const { home, provide } = setup("home", "Xcode");
  assert.notEqual(provide(1).status, 0);
  assert.equal(existsSync(join(home, ".local/bin/git")), false);
  assert.equal(existsSync(join(home, ".zshenv")), false);
});
