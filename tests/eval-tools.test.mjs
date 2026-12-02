// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, readFileSync, realpathSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { afterEach, test } from "node:test";
import { fixture, removeFixtures, root } from "./helpers.mjs";

afterEach(removeFixtures);
const jar = "pinned TLC fixture bytes";
const filename = "tla2tools-v1.7.4.jar";

function repository() {
  const dir = fixture();
  cpSync(join(root, "evals/lib"), join(dir, "evals/lib"), { recursive: true });
  mkdirSync(join(dir, "skills/formal-verify/scripts"), { recursive: true });
  writeFileSync(join(dir, "skills/formal-verify/scripts/tlc.py"), `class Tlc:
    version = "v1.7.4"
    sha256 = "${createHash("sha256").update(jar).digest("hex")}"
`);
  mkdirSync(join(dir, "evals/tla-example"));
  writeFileSync(join(dir, "evals/tla-example/case.yaml"), "name: example\n");
  mkdirSync(join(dir, "custom cache"));
  writeFileSync(join(dir, "custom cache", filename), jar);
  mkdirSync(join(dir, "home"));
  return dir;
}

function provide(dir, env = {}, library = "evals/lib/fixture.sh") {
  return spawnSync("bash", ["-c", 'source "$1"; provide_tools tla', "bash", join(dir, library)], {
    cwd: dir, encoding: "utf8", env: { PATH: process.env.PATH, HOME: join(dir, "home"), ...env },
  });
}

test("TLC fixture respects custom cache and explicit jar precedence", () => {
  for (const explicit of [false, true]) {
    const dir = repository();
    const source = join(dir, "custom cache", filename);
    const env = explicit ? { TLC_JAR: source, TLC_CACHE: join(dir, "missing") } : { TLC_CACHE: join(dir, "custom cache") };
    const result = provide(dir, env);
    assert.equal(result.status, 0, result.stderr);
    assert.equal(readFileSync(join(dir, "home/.cache/tla", filename), "utf8"), jar);
    assert.equal(readFileSync(source, "utf8"), jar);
  }
});

test("prepared evals survive the scaffold's stripped environment without changing the default suite", () => {
  const dir = repository();
  const prepare = () => spawnSync("python3", ["-I", join(dir, "evals/lib/tlc-fixture.py"), "prepare"], {
    cwd: dir, encoding: "utf8", env: { PATH: process.env.PATH, HOME: join(dir, "home"), TLC_CACHE: join(dir, "custom cache") },
  });
  const first = prepare();
  assert.equal(first.status, 0, first.stderr);
  const stage = first.stdout.trim();
  assert.match(stage, /^evals-tlc\.[^/]+$/);
  assert.ok(existsSync(join(dir, stage, "tla-example/case.yaml")));
  assert.equal(existsSync(join(dir, "evals/.tools")), false);
  const result = provide(dir, {}, `${stage}/lib/fixture.sh`);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(join(dir, "home/.cache/tla", filename), "utf8"), jar);
  const provenance = JSON.parse(readFileSync(join(dir, stage, ".tools/tla/provenance.json"), "utf8"));
  assert.equal(provenance.source, realpathSync(join(dir, "custom cache", filename)));
  assert.equal(provenance.sha256, createHash("sha256").update(jar).digest("hex"));
  assert.notEqual(prepare().stdout.trim(), stage);
  writeFileSync(join(dir, stage, ".tools/tla", filename), "tampered jar");
  assert.notEqual(provide(dir, {}, `${stage}/lib/fixture.sh`).status, 0);
});

test("TLC fixture uses the operator's default cache when no override is selected", () => {
  const dir = repository();
  mkdirSync(join(dir, "operator/.cache/tla"), { recursive: true });
  writeFileSync(join(dir, "operator/.cache/tla", filename), jar);
  const result = spawnSync("python3", ["-I", join(dir, "evals/lib/tlc-fixture.py"), "provide", join(dir, "operator"), join(dir, "home")], {
    encoding: "utf8", env: { PATH: process.env.PATH },
  });
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(join(dir, "home/.cache/tla", filename), "utf8"), jar);
});

test("TLC fixture rejects missing and unpinned explicit jars", () => {
  const dir = repository();
  const bad = join(dir, "bad.jar");
  writeFileSync(bad, "another TLC version");
  for (const source of [bad, join(dir, "missing.jar")]) {
    const result = provide(dir, { TLC_JAR: source });
    assert.notEqual(result.status, 0);
    assert.equal(existsSync(join(dir, "home/.cache/tla", filename)), false);
  }
});
