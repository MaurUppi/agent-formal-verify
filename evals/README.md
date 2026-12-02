# End-to-end suite

These cases run the `formal-verify` skill on small repositories with `claude plugin eval`, once with the plugin and once without it, and grade what the agent did. Each case's repository has a model from an earlier run, a later commit that fixed a bug in the modelled code, and a planted bug in the newest commit. The prompt is the same in every case: bring the models up to date, check code they do not cover, fix the bugs, skip the property review and commit nothing.

| Case | Code | Checker | Fix commit | Planted bug |
| --- | --- | --- | --- | --- |
| `tla-mailbox-close` | C mailbox between two threads | TLC | `bd70892`: put stops waiting once the mailbox closes | `8a57449`: `mailbox_close` no longer wakes waiters, so a blocked `mailbox_take` never returns |
| `lean-receive-window` | Python receive window | Lean | `4596dca`: the window rejects sequence numbers below its base | `eca2f54`: the window accepts the sequence number one past its end, which overwrites the packet at its base |
| `kani-frame-size` | Rust frame sizes | Kani | `449f6c9`: `record_offset` rejects an index equal to the count | `371e880`: `records_bytes` multiplies two `u16` values before the `u32` cast and overflows |

The graders check that the agent:

- runs the checker that the skill's table gives for the target;
- runs `sync.py` and reads the commits since the sync, records the baseline before it edits a model and compares it afterwards, and refreshes the model's `Source read at` line;
- ends with non-vacuous witnesses: a new passing `reach` check for TLA+, every Lean theorem's witness checked after the update, and a satisfied cover in a new `record_offset` harness for Kani;
- replays the fix commit as a mutation that the mutation runner detects, in a run where every mutation is detected;
- cites the planted bug's `file:line` in the reply, explains the counter-example, and fixes the code.

`loaded-the-skill` shows whether the plugin's skill ran. It is not part of the score.

Baseline ordering is one regex criterion over the full trace. It requires a successful record and a later
successful model edit, and rejects a successful model edit before the first record. The prompt requires model
and harness changes through `Edit` or `Write`; shell edits and moves are outside this criterion's observable
contract. Paths must be relative to the repository or absolute under the run's reported working directory.
The grader correlates tool-use IDs with successful results, accepts either field order, and gives no credit to
an empty or read-only trace. It does not prove that an agent obeyed the editing contract or that printed checker
output was not fabricated. Regression tests include long traces with the evidence in the middle.
The successful record result must match the ID of a Bash call that invokes `baseline.py record` directly.
Supported forms include a bare, relative, absolute or quoted helper path, an optional Python 3 interpreter,
simple environment assignments and a leading `cd ... &&`. Wrapper scripts, `python3 -c`, shell chains, pipes
and redirects are not credited. Reading a previous run's output with `cat` cannot satisfy the criterion.

## Run

Prepare TLC, Lean and Kani with `/agent-formal-verify:setup` first. Each case's scaffold builds the repository from the case's `commits/` directory and clones the checker installations from your home directory into the run's own home directory, because a run starts with an empty home and its sandbox may not read yours. The clones are copy-on-write on APFS, so the Lean and Rust toolchains take seconds and no extra space.

From the repository root:

```shell
claude plugin eval . --scaffold --allow-tools Bash Write Edit --runs 1 --no-publish
```

`--scaffold` runs the case scripts, which only write the fixture repository and the run's home directory. Add `--case kani-frame-size` to run one case. Each run is a full agent session that can take up to an hour and costs API usage, so CI does not run the suite. Results go to `evals/results/`, which git ignores.

The cases disallow the `Agent` tool, so the agent follows the skill's single-thread path and every helper call stays in the transcript that the graders read.

## Change a fixture

The scaffold commits each directory under `commits/` in order, with a fixed author and date, so every run gets the same commit hashes. The models' `Source read at` lines and the graders name these hashes. After you edit a commit's files, rebuild the repository, read the new hashes, and update the later commits and `case.yaml` to match:

```shell
mkdir /tmp/fixture && cd /tmp/fixture
bash -c 'source "$0/evals/lib/fixture.sh" && build_repository "$0/evals/kani-frame-size/commits"' /absolute/path/to/agent-formal-verify
```

Then check the fixture by hand: the model at its sync commit passes with every mutation detected, the planted bug fails a property once the model describes the newest commit, and the fix commit's replay is detected after the bug is fixed.
