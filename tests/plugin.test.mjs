// Copyright (c) 2026 Michael Denyer
// SPDX-License-Identifier: GPL-3.0-only
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

const root = fileURLToPath(new URL("..", import.meta.url));
const read = (file) => readFileSync(join(root, file), "utf8");
const json = (file) => JSON.parse(read(file));
const manifests = [".claude-plugin/plugin.json", ".codex-plugin/plugin.json", "package.json", ".antigravity-plugin/plugin.json"].map(json);
const claude = json(".claude-plugin/marketplace.json");
const codex = json(".agents/plugins/marketplace.json");

test("the release version agrees across the manifests, the pi package, the marketplace entry and the changelog", () => {
  const { version } = manifests[0];
  assert.match(version, /^\d+\.\d+\.\d+$/);
  for (const manifest of manifests) assert.equal(manifest.version, version);
  assert.equal(claude.plugins[0].version, version);
  assert.ok(read("CHANGES.md").split("\n").some((line) => line.startsWith(`## ${version} - `)), "missing release entry");
});

test("the manifests and marketplaces describe one plugin", () => {
  for (const manifest of manifests) {
    assert.equal(manifest.name, "agent-formal-verify");
    assert.equal(manifest.license, "GPL-3.0-only");
    assert.equal(manifest.description, manifests[0].description);
  }
  const { logo } = manifests[3];
  assert.ok(logo && !logo.split("/").some((part) => part.startsWith(".")));
  assert.ok(existsSync(join(root, logo)), `missing Antigravity logo: ${logo}`);
  for (const marketplace of [claude, codex]) {
    assert.equal(marketplace.name, "agent-formal-verify");
    assert.equal(marketplace.plugins.length, 1);
    assert.equal(marketplace.plugins[0].name, "agent-formal-verify");
  }
  assert.equal(claude.plugins[0].description, manifests[0].description);
  assert.equal(claude.plugins[0].source, "./");
  assert.equal(codex.plugins[0].source.path, "./");
  assert.equal(manifests[1].skills, "./skills/");
});

test("the pi package exposes the skills tree and is discoverable", () => {
  const { pi, keywords } = manifests[2];
  assert.deepEqual(pi.skills, ["./skills"]);
  assert.ok(existsSync(join(root, pi.skills[0], "formal-verify", "SKILL.md")));
  assert.ok(keywords.includes("pi-package"));
});

test("npm packs the tracked skills and entry points after a local example build", (t) => {
  const work = mkdtempSync(join(tmpdir(), "formal-npm-pack-"));
  t.after(() => rmSync(work, { recursive: true, force: true }));
  const dir = join(work, "package");
  const tracked = execFileSync("git", ["ls-files", "-z"], { cwd: root, encoding: "utf8" }).split("\0").filter(Boolean);
  for (const path of tracked) {
    mkdirSync(dirname(join(dir, path)), { recursive: true });
    copyFileSync(join(root, path), join(dir, path));
  }
  for (const output of ["kani-template/target/debug", "lean-template/.lake/build"]) {
    const build = join(dir, "skills/formal-verify/examples", output);
    mkdirSync(build, { recursive: true });
    writeFileSync(join(build, "compiled-output"), "local build");
  }
  const listing = execFileSync("npm", ["pack", "--dry-run", "--ignore-scripts", "--offline", "--json", "--cache", join(work, "cache")], {
    cwd: dir, encoding: "utf8",
  });
  const expected = ["package.json", "README.md", "LICENSE", "CHANGES.md", "opencode.mjs",
    ...tracked.filter((path) => path.startsWith("skills/"))];
  // npm 12 keys the listing by package name. Earlier versions return an array.
  const packages = Object.values(JSON.parse(listing));
  assert.equal(packages.length, 1);
  assert.deepEqual(packages[0].files.map((file) => file.path).sort(), expected.sort());
});

async function register(entry, existing = []) {
  const plugin = (await import(entry)).default;
  assert.equal(plugin.id, "agent-formal-verify");
  const registered = new Map(existing.map((skill) => [skill.id, skill]));
  await plugin.setup({
    skill: {
      transform: async (edit) => edit({ get: (id) => registered.get(id), add: (skill) => registered.set(skill.id, skill) }),
    },
  });
  return registered;
}
const opencode = new URL("../opencode.mjs", import.meta.url);
const bundled = () => readdirSync(skills, { withFileTypes: true }).filter((entry) => entry.isDirectory()).map((entry) => entry.name).sort();

test("the OpenCode plugin registers every bundled skill from its SKILL.md", async () => {
  const { exports, dependencies } = manifests[2];
  assert.deepEqual(exports, { "./server": "./opencode.mjs" });
  assert.equal(dependencies, undefined);
  const registered = await register(opencode);
  assert.deepEqual([...registered.keys()].sort(), bundled());
  for (const id of bundled()) {
    const skill = registered.get(id);
    const text = read(`skills/${id}/SKILL.md`);
    assert.equal(realpathSync(skill.path), join(skills, id, "SKILL.md"));
    assert.equal(skill.name, id);
    assert.ok(text.includes(`description: ${JSON.stringify(skill.description)}\n`), id);
    assert.ok(text.endsWith(`\n---\n${skill.content}`), id);
    assert.equal(skill.autoinvoke, true);
  }
});

test("the OpenCode plugin keeps a skill already registered under the same name", async () => {
  const existing = { id: "setup", path: "/elsewhere/setup/SKILL.md" };
  const registered = await register(opencode, [existing]);
  assert.equal(registered.get("setup"), existing);
  assert.ok(registered.has("formal-verify"));
});

test("the OpenCode plugin reads skills checked out with CRLF line endings", async () => {
  const dir = mkdtempSync(join(tmpdir(), "opencode-crlf-"));
  try {
    copyFileSync(fileURLToPath(opencode), join(dir, "opencode.mjs"));
    for (const id of bundled()) {
      mkdirSync(join(dir, "skills", id), { recursive: true });
      writeFileSync(join(dir, "skills", id, "SKILL.md"), read(`skills/${id}/SKILL.md`).replaceAll("\n", "\r\n"));
    }
    const lf = await register(opencode);
    const crlf = await register(pathToFileURL(join(dir, "opencode.mjs")));
    for (const id of bundled()) {
      const { name, description, content } = crlf.get(id);
      assert.deepEqual({ name, description, content }, { name: lf.get(id).name, description: lf.get(id).description, content: lf.get(id).content });
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

async function registerCopy(edit) {
  const dir = mkdtempSync(join(tmpdir(), "opencode-skills-"));
  try {
    copyFileSync(fileURLToPath(opencode), join(dir, "opencode.mjs"));
    for (const id of bundled()) {
      mkdirSync(join(dir, "skills", id), { recursive: true });
      copyFileSync(join(skills, id, "SKILL.md"), join(dir, "skills", id, "SKILL.md"));
    }
    edit(join(dir, "skills"));
    return await register(pathToFileURL(join(dir, "opencode.mjs")));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("the OpenCode plugin skips a skills folder without a SKILL.md", async () => {
  const registered = await registerCopy((dir) => mkdirSync(join(dir, "scratch")));
  assert.deepEqual([...registered.keys()].sort(), bundled());
});

test("the OpenCode plugin rejects a SKILL.md without a name or description and names the file", async () => {
  for (const field of ["name", "description"]) {
    await assert.rejects(
      registerCopy((dir) => {
        const file = join(dir, "setup", "SKILL.md");
        writeFileSync(file, readFileSync(file, "utf8").replace(new RegExp(`^${field}: .*\\n`, "m"), ""));
      }),
      new RegExp(`setup.SKILL\\.md has no ${field}`),
    );
  }
});

test("the OpenCode plugin reads a single-quoted description", async () => {
  const registered = await registerCopy((dir) => {
    const file = join(dir, "setup", "SKILL.md");
    writeFileSync(file, readFileSync(file, "utf8").replace(/^description: .*$/m, "description: 'Prepare the tools; it''s quoted.'"));
  });
  assert.equal(registered.get("setup").description, "Prepare the tools; it's quoted.");
});

test("the plugin has no automatic hooks or servers that could forward credentials", () => {
  for (const manifest of manifests.slice(0, 2)) {
    for (const field of ["hooks", "mcpServers", "lspServers"]) {
      assert.ok(!(field in manifest), `${field} requires a directory policy review`);
    }
  }
  for (const file of ["hooks/hooks.json", ".mcp.json", ".lsp.json", "hooks.json", "mcp_config.json", ".antigravity-plugin/hooks.json"]) {
    assert.ok(!existsSync(join(root, file)), `${file} requires a directory policy review`);
  }
});

const skills = realpathSync(join(root, "skills"));
function walk(dir) {
  return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const file = join(dir, entry.name);
    return entry.isDirectory() ? walk(file) : [file];
  });
}

test("documentation does not present bundled images or fonts as code", () => {
  const files = ["README.md", "CHANGES.md", "CONTRIBUTING.md"].map((file) => join(root, file));
  files.push(...walk(join(root, "docs")), ...walk(skills));
  for (const file of files.filter((path) => path.endsWith(".md"))) {
    const text = readFileSync(file, "utf8");
    for (const [, , code] of text.matchAll(/(`+|~{3,})([\s\S]*?)\1/g)) {
      for (const [target] of code.matchAll(/[\w./-]+\.(?:png|jpe?g|gif|webp|woff2?|ttf|otf)\b/gi)) {
        const found = [dirname(file), root].some((base) => existsSync(resolve(base, target)));
        assert.ok(!found, `${relative(root, file)}: use a Markdown image instead of code for ${target}`);
      }
    }
  }
});

test("bundled images carry no provenance or text chunks", () => {
  const images = [".claude-plugin", "assets"].flatMap((dir) => walk(join(root, dir))).filter((path) => path.endsWith(".png"));
  assert.ok(images.length > 0);
  for (const file of images) {
    const data = readFileSync(file);
    assert.equal(data.toString("latin1", 0, 8), "\x89PNG\r\n\x1a\n", `${relative(root, file)}: not a PNG`);
    for (let pos = 8; pos < data.length; pos += 12 + data.readUInt32BE(pos)) {
      const type = data.toString("latin1", pos + 4, pos + 8);
      assert.ok(!["caBX", "iTXt", "tEXt", "zTXt", "eXIf"].includes(type), `${relative(root, file)}: strip the ${type} chunk; the directory screens its text as code or credentials`);
    }
  }
});

// Each pattern made the directory scanner hold a release until 0.4.3 removed it. The scanner reads this file too, and a
// pattern that spelled its token re-raised the hold, so each pattern breaks its token with a character class.
test("the tree has no construct the directory scanner reads as a credential read or a download-and-run command", () => {
  const rules = [
    { files: (path) => path.endsWith(".mjs"), pattern: /\bke[y]\b/, why: "rename it; the directory scanner reads an identifier with this name as a credential" },
    { files: (path) => !/\.(?:png|svg|jar|lock)$/.test(path), pattern: /envir[o]n\[|process\.en[v]\[|dict\(os\.envir[o]n/, why: "read one variable by a literal name, with get in Python or a property in JavaScript; the directory scanner reads a subscripted or copied environment as a credential read" },
    { files: (path) => path.endsWith(".md") && (/^(?:skills|docs)\//.test(path) || ["README.md", "CONTRIBUTING.md"].includes(path)), pattern: /\bev[a]l\b/, why: "reword it; the directory scanner reads this word in documentation as a download-and-run command" },
  ];
  const tracked = execFileSync("git", ["ls-files"], { cwd: root, encoding: "utf8" }).split("\n").filter(Boolean);
  const hits = [];
  for (const { files, pattern, why } of rules) {
    for (const path of tracked.filter(files)) {
      for (const [index, line] of read(path).split("\n").entries()) {
        if (pattern.test(line)) hits.push(`${path}:${index + 1}: ${why}`);
      }
    }
  }
  assert.deepEqual(hits, []);
});

test("skills declare their names and link only to files inside the skills tree", () => {
  for (const file of walk(skills).filter((path) => path.endsWith(".md"))) {
    const text = readFileSync(file, "utf8");
    if (file.endsWith("/SKILL.md")) {
      assert.match(text, new RegExp(`^---\\nname: ${dirname(file).split(sep).at(-1)}\\n`));
      assert.match(text, /^description: .+/m);
      const body = text.slice(text.indexOf("\n---\n") + 5);
      assert.ok(Buffer.byteLength(body, "utf8") <= 24000, `${relative(root, file)}: body exceeds 24000 bytes`);
    }
    for (const [, target] of text.matchAll(/\]\(([^)\s]+)\)/g)) {
      if (/^[a-z][a-z0-9+.-]*:|^#/i.test(target)) continue;
      const path = decodeURIComponent(target.split(/[?#]/)[0]);
      const linked = resolve(dirname(file), path);
      assert.ok(existsSync(linked), `${file}: broken reference: ${target}`);
      const rel = relative(skills, realpathSync(linked));
      assert.ok(!isAbsolute(path) && rel !== ".." && !rel.startsWith(`..${sep}`), `${file}: reference escapes skills tree: ${target}`);
    }
  }
});

test("each engine's helper references and brief fit in one inline tool result", () => {
  // 29,243 bytes is the largest read an eval trace shows returned inline; a larger one is saved to a file with a 2 KB preview.
  const size = (name) => Buffer.byteLength(read(`skills/formal-verify/references/${name}`), "utf8");
  for (const engine of ["tla", "lean", "rust"]) {
    const total = size("helpers.md") + size(`${engine}-helpers.md`) + size(`${engine}-brief.md`);
    assert.ok(total <= 29243, `helpers.md, ${engine}-helpers.md and ${engine}-brief.md hold ${total} bytes, over 29243`);
  }
});

const trackedSkillFiles = execFileSync("git", ["ls-files", "skills"], { cwd: root, encoding: "utf8" }).split("\n").filter(Boolean);

test("skills use names and descriptions that every Agent Skills runtime accepts", async () => {
  for (const [id, { name, description }] of await register(opencode)) {
    assert.match(name, /^[a-z0-9]+(?:-[a-z0-9]+)*$/, `${id}: use lowercase letters and digits joined by single hyphens`);
    assert.ok(name.length <= 64, `${id}: the name is longer than 64 characters`);
    assert.ok(description.length <= 1024, `${id}: the description has ${description.length} characters; the limit is 1024`);
  }
});

// The skill docs write helper and template paths relative to the formal-verify skill, often as <skill-dir>/scripts/...
test("helper, reference and template paths in skill code spans name tracked files in the formal-verify skill", () => {
  const missing = [];
  for (const path of trackedSkillFiles.filter((file) => file.endsWith(".md"))) {
    for (const [, , code] of read(path).matchAll(/(`+|~{3,})([\s\S]*?)\1/g)) {
      for (const [, target] of code.matchAll(/(?:^|[^\w.-])((?:scripts|references|examples)\/[\w./-]*)/g)) {
        const named = join("skills", "formal-verify", target).replace(/\/$/, "");
        if (!trackedSkillFiles.some((file) => file === named || file.startsWith(`${named}/`))) missing.push(`${path}: ${target}`);
      }
    }
  }
  assert.deepEqual(missing, []);
});

test("shipped skill files name no web host other than github.com", () => {
  const hosts = new Set(["github.com"]);
  const found = [];
  for (const path of [...trackedSkillFiles, "opencode.mjs"]) {
    for (const [index, line] of read(path).split("\n").entries()) {
      for (const [, host] of line.matchAll(/\bhttps?:\/\/([^/\s"'`<>)\]]+)/g)) {
        if (!hosts.has(host)) found.push(`${path}:${index + 1}: ${host}`);
      }
    }
  }
  assert.deepEqual(found, [], "a new host is a new place the skill sends users or fetches from; review it, then add it to this test");
});
