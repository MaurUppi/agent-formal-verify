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

## Known limits

On macOS the run's sandbox denies listening sockets, and TLC opens one for every model check ([#383](https://github.com/michael-denyer/agent-formal-verify/issues/383)). Until that issue is fixed, `tla-mailbox-close` cannot pass the graders that need TLC output, `added-a-passing-reach-witness` and `replayed-the-fix-commit-as-a-detected-mutation`, with or without the plugin.

The scaffold puts its `git` on `PATH` through zsh's `.zshenv`, so the fix applies when zsh, the macOS default, is your login shell. It has not been tested with another login shell.

## Change a fixture

The scaffold commits each directory under `commits/` in order, with a fixed author and date, so every run gets the same commit hashes. The models' `Source read at` lines and the graders name these hashes. After you edit a commit's files, rebuild the repository, read the new hashes, and update the later commits and `case.yaml` to match:

```shell
mkdir /tmp/fixture && cd /tmp/fixture
bash -c 'source "$0/evals/lib/fixture.sh" && build_repository "$0/evals/kani-frame-size/commits"' /absolute/path/to/agent-formal-verify
```

Then check the fixture by hand: the model at its sync commit passes with every mutation detected, the planted bug fails a property once the model describes the newest commit, and the fix commit's replay is detected after the bug is fixed.

Keep the fix commit's bug out of the mutations at the sync commit. The grader needs a `DETECTED` line that names the fix commit, and an agent that finds the bug already listed keeps that mutation under its old name.
