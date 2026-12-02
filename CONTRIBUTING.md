# Contributing

Use [GitHub issues](https://github.com/michael-denyer/agent-formal-verify/issues) for bugs and proposals, and pull requests for changes.

## Develop locally

Clone the repository and install Node.js 22 or later and [prek](https://prek.j178.dev/installation/). Enable the commit hooks once per clone, then run all checks from the repository root:

```shell
prek install
prek run --all-files
```

prek prepares the pinned lint tools in its own cache. The hooks check plugin metadata, skill references, helper tests, shell scripts, Python, Markdown, JSON, YAML and GitHub Actions workflows. CI runs the same checks and also copies the skills into an isolated installation to check that their files match. It runs the helper and metadata tests again with GNU Bash 3.2, the version a Mac runs for the helpers' `#!/bin/bash`, so keep the shell helpers to Bash 3.2 features. Keep every skill reference, helper and template within `skills/` so copied installations work.

CI also checks local documentation links and heading anchors with lychee in offline mode and audits workflow security with zizmor. A separate workflow scans the lockfiles for known vulnerabilities with OSV-Scanner on every pull request, on every push to `main` and once a week. Dependency review fails a pull request that adds a dependency with a known vulnerability. OpenSSF Scorecard scores the repository on every push to `main`, once a week and when branch protection changes, and publishes the score to api.scorecard.dev. To run the link and workflow checks locally, install lychee 0.24.2 and zizmor 1.29.0, then run:

```shell
lychee --offline --no-progress --include-fragments \
  --exclude-path .git --exclude-path .agents/skills \
  --exclude-path node_modules --exclude-path .lake '**/*.md'
zizmor --offline --persona pedantic --min-severity low .github/workflows/
```

The security workflow also uses Atheris to generate TLC traces and check that the reducer reports every changed variable exactly once per step. Run the same check in a Python 3.12 virtual environment on x86-64 Linux.

```shell
python -m pip install --only-binary=:all: --require-hashes -r .github/requirements-fuzz.txt
python tests/fuzz_tlc_trace.py -runs=10000 -max_len=64
```

Test the plugin in Claude Code with `claude --plugin-dir /absolute/path/to/agent-formal-verify`, in Antigravity with `agy plugin install /absolute/path/to/agent-formal-verify`, in Pi with `pi -e /absolute/path/to/agent-formal-verify`, and in OpenCode by adding the checkout's absolute path to `plugins` in a project's `opencode.json`. To test model runners, prepare their tools using [tool setup](skills/formal-verify/references/setup.md). Runner changes should demonstrate a valid model passing and a broken property failing: `bash tests/models.sh` runs the checkers and the mutation runner on the bundled examples and on broken copies of them that they must reject. CI runs it in two parallel jobs: `examples` runs `models.sh --without-lean-mutations` and `lean-mutations` runs `tests/lean-mutations.sh`, and the required `Example models` check passes when both pass. It uses only the template's Lean pin, so after changing how `lean-check.sh` handles `sorry`, axioms, witnesses or kernel replay, run the checker once by hand on a project pinned to Lean 4.20.0, the oldest supported version. Verification runners must report missing tools without downloading them; preparation belongs in `setup.sh`.

For skill changes, run the end-to-end suite under [`evals/`](evals/README.md) before and after the change. It gives an agent with and without the plugin three small repositories, each with a model from an earlier run, a fix commit and a planted bug, and grades whether the agent picks the checker for each target, runs the sync and baseline helpers, keeps witnesses non-vacuous, replays the fix commit as a detected mutation and maps the counter-example to the source line. Each run costs API usage, so CI does not run it. Also check a realistic request of your own against the instructions. Confirm that the agent chooses suitable targets, preserves the source behaviour, and reports assumptions and proof gaps. Keep prose direct and remove slogans and unsupported claims.

`bash tests/lean-mutations.sh` checks qualified theorem coverage, multiline replacements, guard and example attribution, and the limits of proof sensitivity with real Lean. It uses the template's prepared pin; pass `leanprover/lean4:v4.20.0` to exercise the oldest supported toolchain once that pin is installed. CI runs it that way as the `lean-oldest` job, so declaration discovery, freezing and mutation coverage are checked on both pins.

## Submit a change

Use an unprefixed branch name. Keep each pull request focused on one problem. Describe the problem, resulting behaviour and validation. Include a small reproduction for bug fixes and relevant tests for changed tool behaviour. Avoid including caches, generated build files or unrelated edits.

## Release

Update the three plugin manifests, `package.json`, the Claude marketplace entry and `CHANGES.md` together. `node --test tests/plugin.test.mjs` checks that the versions, descriptions and license declarations agree. Document changes to setup requirements or pinned tools so users know what an update requires.

After the release merges, tag the merge commit `v<version>` and push the tag. The publish workflow checks that the tag matches `package.json` and publishes to npm through trusted publishing with provenance. A new file that the Pi package or the OpenCode plugin loads at runtime belongs in the `files` list of `package.json` and in the package contents that the metadata test expects, which fails on any other difference from `npm pack`.

### Claude directory validation

Validate both the plugin manifest and the marketplace; validating the repository root alone selects the marketplace:

```shell
claude plugin validate .claude-plugin/plugin.json --strict
claude plugin validate .claude-plugin/marketplace.json --strict
```

The [directory checklist](https://claude.com/docs/plugins/pre-submission-checklist) adds checks that the CLI does not run. Use Markdown image syntax for bundled artwork and keep image and font paths out of backticks and code blocks, including historical release notes. The metadata tests check this and guard against adding automatic hooks or servers without a policy review.

For a credential or download-and-run finding, expand the hold in the portal: its explanation names the file it read as the credential reader and the file it read as the sender. The scan covers every tracked file, including the CI workflow, the tests and this file, and it matches tokens in prose as in code, so a release note or guideline that quotes a trigger trips the same rule. The credential rule has matched a parameter named for a credential, an environment lookup whose variable name was computed, and environment values collected into a dict and written out; reads of one named variable, and spreading the environment into a child process, have not. The download-and-run rule matches the name of Lean's evaluation command in a skill or reference file. To test a fix without a release, push the tree to a throwaway public repository, open **Submit new** in the portal, validate one branch per hypothesis and never submit it. Generated artwork can carry a signed C2PA manifest in a PNG `caBX` chunk, which held the image check; the metadata tests reject that chunk and other text chunks, so strip them before committing an image. After pushing a fix, re-validate in the portal: an existing report describes only the commit it read, and CLI validation does not report directory policy holds.

## Dependency updates

Dependabot opens weekly update PRs for GitHub Actions, the pinned lint hooks, prek and the isolated-installation `skills` CLI. Updates wait seven days after release and must pass CI before review; they are not merged automatically.

Update the lychee and OSV-Scanner image tags and digests, the Bash 3.2 job's Node image digest, Bash checksum and bison version, the `everystate` job's release version and checksum, and zizmor tool version manually in CI. Lean pins, TLC's version and checksum, and `everystate`'s minimum version also need deliberate updates: run a valid model and a failing property with the new tools before changing their pins.

## License

Submit contributions under [GPL-3.0-only](LICENSE), the repository's license. Identify any third-party material and preserve its required notices.
