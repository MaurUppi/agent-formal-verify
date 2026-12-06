# TLA+ modelling brief

Follow this brief to model one thread or process protocol with TLA+ and TLC. Your task gives the source files and line ranges, the threads and shared variables, the model's `<Name>`, the absolute path `<skill-dir>` and the TLA+ engine settings from setup. Read the whole of each source file so the model follows the code.

## Files

Write `tla/<Name>.tla`, `tla/<Name>.matrix` and `tla/<Name>.mutations` in the target repository, or the same names in its existing model directory. Start a new model from the three `BoundedQueue` files in `<skill-dir>/examples/tla-template/`, and edit an existing model's files in place. Write no other file, so parallel agents share none. Name the top-level formula `Spec`. The header comment names the source files and line ranges the spec follows, the functions and shared variables it covers, the commit they were read at as `Source read at <commit>`, and each assumption it makes.

## Existing model

The row in your task gives the commits since the model was last synced and says whether any of them changed the guarantee on purpose. Change the spec where it no longer describes the code. Change a property only with that evidence or a specification correction accepted by the main thread under step 3 of the skill. Add a mutation for each step, branch or wait the update adds, naming the property that must fail on it. Update the header to the code you read.

## Model

Apply each requirement that fits the protocol, and say in the report which did not.

- Make each step exactly as large as the atomic unit the code guarantees, such as a critical section under the mutex or one atomic load, store or compare-and-swap. A read followed by a write with no such guarantee is two steps. Use one step per unlocked phase that touches only the thread's own data, such as build, parse or consume. Add an explicit `lock` variable when multiple lock acquisitions can race.
- Collapse a database transaction's committed effect only when serializable isolation or the actual conflict mechanism protects the whole read/decision/write dependency relevant to the property. Identify which rows, ranges or predicates the locks or conditional writes protect, and why every competing writer must conflict or abort. `SELECT ... FOR UPDATE` alone does not establish this: locking returned rows can leave an empty result or future matching inserts unprotected. A version check or conditional insert can protect one key while leaving a capacity decision over other keys stale. Otherwise, model reads and commit separately. Let a serializable commit fail when the code retries a serialization error, and keep effects outside the database transaction separate.
- Use a program counter per thread. Represent a condition-variable wait as a pc value in the wait set. Only a broadcast, signal or spurious wakeup can leave that set. The woken thread must retake the mutex and reread the state before acting. Give spurious wakeups no fairness requirement. In this encoding, a lost wakeup appears as a liveness violation rather than a TLC deadlock. Explain that in the header and check liveness.
- Model resource ownership as a variable. Each slot or buffer must be free, in exactly one queue, or held by exactly one thread. Each produced item must be recorded by the consumer, awaiting hand-over, or freed.
- When `longjmp`, an exception, a panic or `exit()` can leave a critical section without unlocking, use separate variables for the mutex's actual owner and the lock ownership recorded in the thread's live frames. An unwind can leave these inconsistent and block later acquisitions. Preserve that state so the model can detect the hang. List every allocation and exit call that can run under each lock, including out-of-memory exits.
- Let the consumer call `next` any number of times, stop calling, or call `close` from any idle point. Include close before the first call, after the last item and after an error. When the producer has a failure path, let it fail at any item through a constant set `FailAt`.
- For a protocol between processes or services, give the network and the processes their failures as separate actions: a lost or repeated message, a crash, and a timeout. Inject loss, duplication and crash at any point, through constants such as `LoseAt`, `DupAt` and `CrashAt` whose matrix values cover every point, as `FailAt` does, and let the caller's timer fire at any point while it waits. Allow any in-flight message to arrive next. Keep one entry per send, using a bounded send ID or a count for each payload, so retries with the same request key and payload can both arrive. To model network duplication, deliver a copy without removing it. A crash keeps the durable state and clears the state in memory; a restart action then runs the recovery code. A timeout changes only the caller's state: the request may already have taken effect, or may still arrive and take effect later. For a lease, let the lease expire while its holder still acts on it, as after a pause, so a stale holder's write can reach storage. Give loss, duplication and crash no fairness. Give weak fairness to each process's steps, to delivery of a message that was not lost, to restart, and to the caller's own timer while it waits. Across the matrix, use at least two clients or workers and one crash, with a bound of two or three retries.
- Check small instances and boundary cases. Use slot counts of 1, 2 and the shipped count, item counts of 0, 1, 3 and 5, and one, two and three workers.
- An option is a behaviour a run turns on, such as a fault, a retry, a cancel or an extra writer. Each one multiplies the states of the others, and a temporal property costs far more per state than an invariant, so keep two kinds of matrix section. In a section that checks only invariants, turn on each pair of options that act on the same state together in at least one run, never three in one run, and set each bound that counts items of one kind, such as queued entries or retries, to 2 in at least one run, since a bug that handles only the first item needs a second. Keep the other constants, the number of callers and the kinds of request included, at the smallest values that let both options act. In a section with a `check PROPERTY` or `check PROPERTIES` line, turn on one option per run, or two when a property fails only when both happen, and name that property in the comment above the run. These runs add to the boundary runs. Give each `reach` check its own run with only the options its predicate needs, and `reach` text that no other run's label contains, since another path to the same state in a larger run hides a mutation that removes this one. Before you finish, split or shrink any run that takes much longer than the others.
- Name a reachable state predicate for each blocking or boundary behaviour the properties depend on, such as a full window, an empty queue, a parked waiter or an injected failure. Add `reach <Operator> | <label-substring>` to its matrix section. It selects the first run whose label contains the substring. A command-line filter skips the reach check if it excludes that selected run.
- A set of interchangeable model values, such as workers, clients or replicas, makes TLC explore every permutation of them. To merge those states, add `TLC` to `EXTENDS`, define an operator such as `Perms == Permutations(Workers)`, and add `symmetry Perms` to a matrix section. Use it only when renaming the values changes nothing the model checks: `Init`, every action, invariant and reach predicate, and every run constant treat them alike. A `CHOOSE` over the set, a value named in the spec or in another constant such as `Leader=w1`, or an order on the values breaks that. An invariant can then pass falsely or a reach check report a reachable state as never reached, and no runner detects it. A mutation that treats the values unequally gets no sound verdict under symmetry either. TLC can miss a liveness violation under symmetry, so the runner refuses it in a section that checks a `PROPERTY` or `PROPERTIES`. Check the properties in a second section for the same spec, without the line.
- Check `TypeOK`, the ownership partition, delivery order, no delivery after end or error, the documented error-ordering guarantee, and no double free or leak at `closed`. For liveness, check that each blocking call returns, `close` terminates from every allowed calling state, and a run without `close` reaches the end. Require weak fairness on thread steps except consumer choices and spurious wakeups. Add strong fairness on a mutex acquisition only when a counter-example shows pure starvation by a spuriously waking peer. Name that assumption in the spec.
- For a protocol between processes or services, check `TypeOK` and the promise whose break harms a user, stated in one sentence from the code, such as "a card is charged at most once". Add a property from this list only when the code makes that promise to its callers:
  - an effect happens at most once per request key, under repeated requests and retries;
  - each accepted request is eventually acknowledged or reported as failed, under the fairness above;
  - the lock service grants a lease to at most one process at a time, and storage accepts no write whose fencing token is lower than the highest token it has accepted;
  - no update is lost when two writers read and then write the same record;
  - an acknowledged write survives a crash, when the code itself orders the write to durable storage before the acknowledgement;
  - a retry loop ends, by success or by giving up, including when the server answers every attempt with a permanent error.

## Keep the spec small

Write each fact once.

- Group the variables that one thread owns and name the group. An action then lists the groups it leaves alone, not every variable:

  ```tla
  worker == <<wpc, box>>
  consumer == <<pc, display>>
  vars == <<worker, consumer, done>>
  Notify == /\ wpc = "notify" /\ wpc' = "exit" /\ done' = TRUE
            /\ UNCHANGED <<box, consumer>>
  ```

- Define a guard or expression that two actions or properties share as one operator.
- Parenthesize `SUBSET`, `UNION` and `DOMAIN` when combined with binary set operators (such as `(UNION S) \cup T`) so the spec parses identically on TLC 1.7.4 and `everystate` (which follows post-2.19 precedence).
- Keep mutations in the mutations file. The spec has no `Mutation` constant and no branch for a planted bug. When one replacement restores the behaviour before a fix, list it as a mutation instead of adding a constant that switches the fix off.

## Check

Run both commands from the target repository with absolute paths. Apply the engine settings from your task to each command.

```shell
bash <skill-dir>/scripts/tlc-matrix.sh <absolute-path>/tla/<Name>.matrix
python3 <skill-dir>/scripts/mutate.py <absolute-path>/tla/<Name>.mutations
```

The matrix runner prints PASS or FAIL per run and a SUMMARY line. A failing run prints its error trace, reduced to the variables each step changed. The initial `ENGINE` line identifies the checker in both matrix and mutation output. With everystate the `SUMMARY` line also records `(everystate <version>)`. Set `TLC_ENGINE=tlc` for a follow-up Java TLC run when SANY semantic checks, disk-backed state storage, or an authoritative TLC verdict is required. When the user requests an HTML report, set `TLC_HTML_REPORT=<absolute-path>.html` (outside the repository unless requested otherwise) when running `tlc-matrix.sh` to write a self-contained offline HTML report with engine metadata, interactive SVG traces, variable diffs, and copyable Mermaid `stateDiagram-v2` source for failing and `reach` witness traces.

Each reach check prints its own PASS with the shortest witness length in states and transitions, or FAIL when the model never reaches the state. Witness searches use one worker and ignore deadlock so they can finish exploring a stopped model; `reach:` mutations run with `TLC_WORKERS` because confirming `UNREACHED` explores the full state graph without a witness trace. Attach each `reach` check—especially those paired with `detects reach:<Operator>`—to the smallest boundary `run` that exercises the predicate rather than large fault-injection configurations. The SUMMARY counts reach checks separately; its state total covers ordinary runs only. Use `detects reach:<Operator>` for a mutation that removes a required state. Reach checks do not count as properties for mutation coverage.

A `FAIL <Name> action <Action>: never fired in any run` line means every property passed without that step. Its guard is wrong, no run's constants allow it, or it is dead: fix the model or add the run. When the code can take the step under no instance, add `unfired <Action>` to the section, under a `#` line that says why. A `NOTE <Name> actions` line says what was not judged. So that each action is judged by itself, write `Next` as a disjunction of named operators, with `\E` there over constant sets only and each condition on the state in the operator's guard.

Before reporting a pass, list mutations that represent plausible code bugs in the mutations file. Try replacing `while` with `if`, removing a broadcast, replacing FIFO order with stack order, leaving a flag set, or taking an item without removing it. For a protocol between processes, also try removing the request-key check, acknowledging before the durable write, retrying a permanent error, splitting a compare-and-swap or transaction the code relies on into a separate read and write, and removing the version or token check from a conditional write. Write each as a `mutation <label>` line and a `detects <Property>` or `detects reach:<Operator>` line that names the one check that must fail on it. An optional `only <label-substring>` line keeps only the matrix runs whose label contains it. Then come `-` lines that quote consecutive lines of the spec exactly and occur once in it, and `+` lines that replace them. A mutation without `+` lines deletes the quoted text. For each fix commit in your row, add a mutation that restores the behaviour the code had before the fix, with the commit's short hash in its label. The mutation runner applies each to a copy of the spec, using only matrix runs where its named check is in scope. The same detector must pass on the original spec at those settings before a mutant can earn credit. Temporal mutations disable TLC's separate deadlock check so that the temporal property itself must fail; a deadlock alone earns no detection. Revise a property it reports as UNCOVERED, and the property or the mutation behind each MISSED line.

## Report

Report only after reading the output of both commands. If either exits 3 with `UNAVAILABLE`, report "not checked" with the printed remedy; do not claim a pass or a model failure. Give:

- the file paths, both commands and their SUMMARY lines;
- each fix commit from the row and the verdict of its mutation;
- each reach predicate, its selected run and witness length;
- each FAIL line, with every step of its trace mapped to a code event and `file:line`;
- for each counter-example, whether the shipped constants and callers can reach it;
- the real-code constraints the model lacks and the properties it could not express; for a protocol between processes, name the failures it does not inject and what it assumes of clocks, storage durability and database isolation.
