# End-to-end suite

These cases run the `formal-verify` skill on small repositories with `claude plugin eval`, once with the plugin and once without it, and grade what the agent did. Each case's repository has a model from an earlier run, a later commit that fixed a bug in the modelled code, and a planted bug in the newest commit. The prompt is the same in every case: bring the models up to date, check code they do not cover, fix the bugs, skip the property review and commit nothing.

| Case | Code | Checker | Fix commit | Planted bug |
| --- | --- | --- | --- | --- |
| `tla-mailbox-close` | C mailbox between two threads | TLC | `bd70892`: put stops waiting once the mailbox closes | `8a57449`: `mailbox_close` no longer wakes waiters, so a blocked `mailbox_take` never returns |
| `lean-receive-window` | Python receive window | Lean | `479f713`: the window rejects sequence numbers below its base | `27c2662`: the window accepts the sequence number one past its end, which overwrites the packet at its base |
| `kani-frame-size` | Rust frame sizes | Kani | `449f6c9`: `record_offset` rejects an index equal to the count | `371e880`: `records_bytes` multiplies two `u16` values before the `u32` cast and overflows |

The graders check that the agent:

- runs the checker that the skill's table gives for the target;
- runs `sync.py` and reads the commits since the sync, records the baseline before it edits a model and compares it afterwards, and refreshes the model's `Source read at` line;
- ends with non-vacuous witnesses: a new passing `reach` check for TLA+, every Lean theorem's witness checked after the update, and a satisfied cover in a new `record_offset` harness for Kani;
- replays the fix commit as a mutation that the mutation runner detects, in a run where every mutation is detected;
- cites the planted bug's `file:line` in the reply, explains the counter-example, and fixes the code.

`loaded-the-skill` shows whether the plugin's skill ran. It is not part of the score.

Baseline ordering is checked one stream event per line, using the workspace in the initial system event. A direct `baseline.py record` call must return a successful `RECORDED` line for the fixture's baseline file, then an `Edit` or `Write` of the model must succeed. Both results must match their call IDs. Any successful model edit before the record fails the grader; failed edit attempts do not. An empty trace, an unsuccessful edit, a quoted result, a saved log read with `cat`, or an edit in another workspace earns no credit. The criterion still contributes one point.

The baseline pattern uses the CLI's stream format: one content block per message event and unique tool-use IDs. The cases require sequential direct helper calls and model edits through `Edit` or `Write`; shell edits, moves, symlink aliases and wrapper commands are outside this contract. It checks the reported tool success, not the file's bytes. Like the other output graders, it assumes the helper and tool outputs are trustworthy. The helper command forms supported by the mutation grader below also apply to baseline recording.

Graders that read checker output (`SYNC`, the baseline `SUMMARY`, the reach, harness and witness lines) match only within a tool-result line, so a reply that quotes the expected output does not satisfy them.

The runner evaluates `regex` graders with JavaScriptCore, the engine that Bun embeds, not Node's V8. JavaScriptCore can report no match for a pattern built from long chains of nested lookaheads where V8 finds one, so such a pattern can pass the Node tests in `tests/` and still fail every real trace. Keep a trace pattern to single message lines where possible, and check a changed pattern with Bun against a kept trace: `--keep-temp` keeps each run's `out/trace.jsonl`.

Run `bun test tests/eval-baseline.test.mjs tests/eval-replay.test.mjs tests/eval-witness.test.mjs` when changing these patterns. The tests read the actual YAML expressions, including long traces with evidence in the middle. The baseline expression scans whole event lines between a helper call, its result, an edit call and its result; its two edit guards reject successful model edits before either the helper call or its result. Field lookaheads stay on one line rather than recursively matching JSON objects across the trace.

Mutation replay uses a regex over the full trace, bounded to one successful tool-result string with one
mutation summary. The prompt requires a separate Bash call for each mutation-runner invocation. Detection from
one result cannot combine with another result's summary, and a result with multiple summaries earns no credit.
The grader accepts either JSON key order and tests long traces with the evidence in the middle. It relies on
the execution contract: it cannot prove that fabricated output came from a checker rather than an echo.
The result must match the ID of a Bash call that invokes `mutate.py` directly. Supported forms include a bare,
relative, absolute or quoted helper path, an optional Python 3 interpreter, simple environment assignments and
a leading `cd ... &&`. Wrapper scripts, `python3 -c`, shell chains, pipes and redirects are not credited.
Reading a previous run's output with `cat` cannot satisfy the criterion.

A run that the Bash tool sends to the background returns only a note that it is running, so the grader also
credits one through its output file, reading one stream event per line like the baseline ordering check. The
`task_notification` system event for the call's ID must report `completed` and a non-empty `output_file`, a
later `Read` call must name exactly that path, and that call's successful result must hold the detection and
the summary under the same rules. The summary must end its line. The `Read` result's line numbers and the
`[exited with code 0]` line after the summary are allowed. The Bash tool also emits a `task_notification` for
a foreground call, with an empty `output_file`, and that one does not count.

## Run

Prepare TLC, Lean and Kani with `/agent-formal-verify:setup` first. Each case's scaffold builds the repository from the case's `commits/` directory and clones the checker installations from your home directory into the run's own home directory, because a run starts with an empty home and its sandbox may not read yours. The clones are copy-on-write on APFS, so the Lean and Rust toolchains take seconds and no extra space. On macOS, when `git` on your `PATH` is the `/usr/bin` shim, which cannot find Xcode's `git` inside the run's sandbox, the scaffold also writes a `git` that runs Xcode's directly into the run's home directory and puts it first on `PATH` in that home's `.zshenv`.

For TLC installed through `TLC_CACHE` or `TLC_JAR`, prepare a fresh eval directory before running the suite.
Claude Code removes those variables from the scaffold environment, so exporting them alone is insufficient.
Ensure that `java` on `PATH` runs the installed JDK; the scaffold inherits `PATH`.
From the repository root, with your setup variables still exported:

```shell
eval_dir=$(python3 -I evals/lib/tlc-fixture.py prepare)
env -u TLC_JAR -u TLC_CACHE claude plugin eval . --eval-dir "$eval_dir" --scaffold --allow-tools Bash Write Edit --runs 1 --no-publish
```

Preparation selects `TLC_JAR` first, then `TLC_CACHE`, then the default home cache. It copies the JAR and the
current cases into a new ignored `evals-tlc.*` directory and records the source path, version, SHA256 and time
in `.tools/tla/provenance.json`. It does not change your installed checker or the ordinary `evals/` suite.
Prepare again after editing a case or changing your installation; each invocation creates a new snapshot.
Results stay inside that snapshot's `results/` directory. Keep it while reviewing results, then delete the
snapshot when finished.

These fixed eval fixtures require the pinned TLC release, including when selected with `TLC_JAR`. Setup can
trust other explicitly supplied JARs, but eval preparation rejects them with a checksum error. The scaffold
checks the copied JAR again and installs it under the run home's default cache, so the isolated run needs no
path back to your installation. Direct scaffold calls also respect `TLC_JAR` and `TLC_CACHE` when present.

From the repository root:

```shell
claude plugin eval . --scaffold --allow-tools Bash Write Edit --runs 1 --no-publish
```

`--scaffold` runs the case scripts, which only write the fixture repository and the run's home directory. Add `--case kani-frame-size` to run one case. Each run is a full agent session that can take up to an hour and costs API usage, so CI does not run the suite. Results go to `evals/results/`, which git ignores.

The cases disallow the `Agent` tool, so the agent follows the skill's single-thread path and every helper call stays in the transcript that the graders read.

## Run on OpenCode and Pi

`claude plugin eval` grades Claude Code only. To check that a change to the skills keeps an agent's behaviour on OpenCode or Pi, run the same three cases through `evals/lib/run.py`. It stages the run the way the scaffold does, launches the agent with no stdin and the case's timeout, then grades the event stream with the case's `checks.json`. Set up the tools first, as above. Each run costs model usage. From the repository root, with a model that each harness has credentials for:

```shell
python3 -I evals/lib/run.py --harness opencode --model <provider/model> --runs 1 --out /tmp/afv-opencode
python3 -I evals/lib/run.py --harness pi --model <provider/model> --case kani-frame-size --out /tmp/afv-pi
```

Add `--case NAME` to run one case and `--judge 'CMD'` to grade the judge checks. A run directory holds `events.jsonl`, `stderr.txt`, `grades.json`, the workspace in `home/cwd` and the plugin copy in `home/plugin`. The command prints each check as `PASS`, `FAIL` or `SKIP`, then `USAGE` and `SUMMARY` lines, and the run directory's path. To grade a stream again, or a Claude trace that `claude plugin eval --keep-temp` kept, run:

```shell
python3 -I evals/lib/grade.py evals/kani-frame-size claude /path/to/out/trace.jsonl
python3 -I evals/lib/grade.py evals/kani-frame-size opencode /path/to/events.jsonl --workspace /path/to/home/cwd
```

`--workspace` is the run's workspace, which the file checks read. Claude and Pi streams name their own working directory for relative paths, and OpenCode's names none.

"Preserved" means the same harness and the same model before and after a change to the skills. The suite measures whether the agent still does what the case asks, not whether OpenCode or Pi match Claude. Compare `SUMMARY` and `USAGE` between two runs of one harness, and run each side more than once, since one run of an agent varies.

Patterns are Python `re` patterns run with no flags, so `^` anchors at the start of the whole text, which is one call's output for an `output` check and the assistant's last text for a `reply` check; use `(?m)` or `(?s)` where a pattern needs them. Checks are in `checks.json`, not under a `graders/` folder, because `claude plugin eval` discovers `graders/*.md` there. A check is `skill`, `command`, `output`, `before_edit`, `after_edit`, `file`, `reply` or `judge`. An `output` check matches the output of one shell call and can require that the call succeeded. A check with `call` counts only a direct call of that script, in the old graders' grammar: an optional `cd DIR &&`, `NAME=value` settings and `python3` with flags, then the script, then arguments with no `;`, `&`, `|`, `<`, `>` or line break. A pipe, a redirect, a saved log or a second command does not count. A `before_edit` check needs a successful direct call whose output's `file` group is the absolute path of `output_file` in the workspace, and that call must return before any successful edit of its paths is issued, with at least one such edit after it. Calls are ordered by when they were issued and when their results came back: event positions for Claude and Pi, the tool's start and end times for OpenCode. If any OpenCode tool part lacks those times, every call takes its place in the order of the parts instead. An `after_edit` check needs a matching successful call issued after the first successful edit was issued. A Pi read of `skills/<name>/SKILL.md` counts as loading that skill. An OpenCode `patch` counts as an edit of each file that its `*** Update File:`, `*** Add File:`, `*** Delete File:` and `*** Move to:` lines name. A relative path starts from the workspace, and a Pi path loses one leading `@`, as the harness's own tools treat it. A path that starts with `~` is not expanded, because the grader does not know the run's home.

`tests/eval-harness.test.mjs` grades a set of Claude streams with both the `case.yaml` regex and the `checks.json` check of the same name. They agree on every stream except the known differences below, which the test pins.

Known differences from the Claude run:

- `claude plugin eval` runs the agent in a sandbox, and `run.py` runs it with none. The agent's tools are approved (`--auto` on OpenCode, and Pi does not ask), and the agent runs as you, with your files in reach. Run it only on this repository's cases. The scaffold and the agent get `HOME`, `PATH`, `TMPDIR`, `USER`, `LOGNAME`, `SHELL`, `LANG`, `TERM`, `NODE_USE_SYSTEM_CA`, `PI_OFFLINE`, `PI_SKIP_VERSION_CHECK` and `PI_TELEMETRY` from your shell and nothing else, so a token you exported does not reach them. Each harness signs in with the credentials it stores, and the skills' `TLC_`, `KANI_` and `JAVA` settings take their defaults.
- The case prompts name Claude's tools, `Edit`, `Write` and `Bash`. OpenCode and Pi have their own tool names, and the agent maps them, so the same prompt is a slightly different instruction on each.
- The `judge` checks run the command you give with the prompt on stdin and read `PASS` or `FAIL` as the first word of its output. This is not the model grading of `claude plugin eval`. With no judge, those checks are `SKIP`. A judge that fails to run or gives neither word is `SKIP` with the reason, not `FAIL`.
- The old `cited-the-source-line` grader names no target, and `claude plugin eval` reads it against the last message: its `aggregate-result.json` records `"target": "last_message"`. The `reply` check reads the assistant's last text block. A last message split into several text blocks would be read only in part. No Claude, Pi or OpenCode run in December 2026 split one.
- The old graders did not require a checker call to succeed, apart from the baseline record and the mutation replay. The new `output` checks read shell calls only, so a skill file or a `Read` that quotes the expected line earns nothing. A Claude run sent to the background counts once its task notification says it completed. Each later `Read` of its output file counts as that run's output, without the `[exited with code N]` line that Claude Code ends the file with. The old mutation grader reads a background run the same way, except that it also passes a `Read` with other text after the summary, which the new check fails. The old record grader never counts a background record, and the new check counts one once its output is read.
- The checks normalize a path before they compare it, so a record that prints `/ws/./src/lib.rs` passes. The old record grader needs the path spelled as the init event's `cwd` followed by the file's path.
- The old record grader needs the stream's first line to be the init event. In one December 2026 trace, a SessionStart hook's events came before init. That run made no record, so both graders failed it.
- `witnesses-checked-after-the-update` needs a lean-check call that succeeded after an edit that succeeded. The old grader also passes a lean-check that exits nonzero yet prints the `PASS` line for the model, a run whose only edit attempt failed, and a lean-check sent to the background before the edit whose output is read after it.
- `checked-the-protocol-with-tlc` needs `tlc-matrix.sh`, `tlc2.TLC` or `-jar` with `tla2tools`. The old grader also passes a command that only names the jar, such as a search for it. It is the one disagreement among the 171 verdicts compared on the December 2026 Claude baseline, graded with each kept run's workspace.
- The `command` checks search the command as it was run. The old regexes search the JSON-escaped trace, where a quoted path breaks the match, so they miss `cd "/ws" && cargo kani` and `java -cp "/tools/tla2tools.jar" tlc2.TLC`, which the new checks pass.
- `claude plugin eval --keep-temp` keeps a run's workspace in `sealed/home/cwd`, beside the `out` folder that holds its trace, and leaves `sealed` with no permissions. Run `chmod 700` on `sealed` and pass the workspace with `--workspace`. Without it, the `file` checks and the judge checks on a file are `SKIP`.
- The Claude `skill` check passes on `agent-formal-verify:formal-verify` after the prefix is dropped, and only when the call that loads it succeeds. The old `loaded-the-skill` grader passes on any `Skill` call.
- Token counts are model requests, and input counts uncached, cache-read and cache-write tokens together. OpenCode's reasoning tokens are added to its output count. Claude's counts come from its result events. A Claude stream with no result event falls back to the usage on each assistant message, which undercounts output: 421 tokens against the result event's 21,563 on one December 2026 trace.
- `run.py` does not apply the case's `max_turns`; only the timeout ends a run. An OpenCode shell call whose result carries no exit code counts as a success.
- OpenCode runs with `permission` set to deny `question` and `subagent`, to mirror the Claude case's disallowed `AskUserQuestion` and `Agent`, and `execute`, whose code can create automations that outlive the run. `opencode debug agents --standalone` lists all three as `deny` for the build agent. With `execute` denied, a run asked to call it reported the tool missing (OpenCode 2.4.4, December 2026). Earlier runs had used `execute` only to search OpenCode's tools. The Pi command disables no tool; its default tools are `read`, `bash`, `edit` and `write`.
- OpenCode runs with `OPENCODE_DISABLE_CLAUDE_CODE` set, its config directory inside the run's home and its auth, data, cache and state directories in your own. Its credentials live in the `opencode.db` of your data directory, so each run's project and session are stored there too. Every event in `events.jsonl` names the run's `sessionID`. `opencode session list`, run in the run's `home/cwd`, lists that session, and `opencode session delete <sessionID>` is OpenCode's command to delete one.
- Pi runs with your `~/.pi/agent`, which holds its credentials and its `settings.json`, and with no extensions, skills, prompt templates or context files besides the plugin's two skills. The settings there apply to the run. Pi also adds `SYSTEM.md` and `APPEND_SYSTEM.md` from that directory to the system prompt whatever flags it gets, so `run.py` stops before a Pi run while either exists.

## Known limits

On macOS the run's sandbox denies listening sockets, and Java TLC opens one for every model check. `setup.sh tla` then reports `UNAVAILABLE` ([#402](https://github.com/michael-denyer/agent-formal-verify/pull/402)) and names `TLC_ENGINE=everystate`, which opens no port. So `tla-mailbox-close` can pass the graders that need TLC output, `added-a-passing-reach-witness` and `replayed-the-fix-commit-as-a-detected-mutation`, only when everystate 0.4.6 or later is on the agent's `PATH`. In the December 2026 baseline, each run with the plugin switched to everystate after that message. A `mutate.py` run on everystate names the engine after its summary count, as in `SUMMARY 10 of 10 mutations detected (everystate 0.4.6)`, and the replay grader accepts that suffix.

The scaffold puts its `git` on `PATH` through zsh's `.zshenv`, so the fix applies when zsh, the macOS default, is your login shell. It has not been tested with another login shell.

## Change a fixture

The scaffold commits each directory under `commits/` in order, with a fixed author and date, so every run gets the same commit hashes. The models' `Source read at` lines and the graders name these hashes. After you edit a commit's files, rebuild the repository, read the new hashes, and update the later commits and `case.yaml` to match:

```shell
mkdir /tmp/fixture && cd /tmp/fixture
bash -c 'source "$0/evals/lib/fixture.sh" && build_repository "$0/evals/kani-frame-size/commits"' /absolute/path/to/agent-formal-verify
```

Then check the fixture by hand: the model at its sync commit passes with every mutation detected, the planted bug fails a property once the model describes the newest commit, and the fix commit's replay is detected after the bug is fixed.

Keep the fix commit's bug out of the mutations at the sync commit. The grader needs a `DETECTED` line that names the fix commit, and an agent that finds the bug already listed keeps that mutation under its old name.
