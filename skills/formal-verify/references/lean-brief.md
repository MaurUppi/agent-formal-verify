# Lean modelling brief

Follow this brief to prove one sequential or arithmetic property with Lean 4. Your task gives the source files and line ranges, the functions with their integer types, the property, the model's `<Name>`, the absolute path of the Lake project and the absolute path `<skill-dir>`.

## Files

Write `Model/<Name>.lean`, `Model/<Name>.mutations` and `Model/<Name>.statements` in the Lake project. Start a new model from the `BoundedQueue` files in `<skill-dir>/examples/lean-template/Model/`, and edit an existing model's files in place. Write no other file, so parallel agents share none. Put every declaration in `namespace <Name>`: the checker audits the project's modules together, and equal names clash. The header comment names the source files and line ranges the model follows, the functions it covers, the commit they were read at as `Source read at <commit>`, and each assumption it makes.

Every `.lean` file in the project must belong to a library in the lakefile. With the template's lakefile, that is every file under `Model/`. Add Mathlib only when the arithmetic needs it, since its dependencies can increase setup and build time.

## Existing model

The row in your task gives the commits since the model was last synced and says whether any of them changed the guarantee on purpose. Change the transcription where it no longer describes the code. Change a theorem statement only with that evidence or a specification correction accepted by the main thread under step 3 of the skill. Re-freeze after either change, as the Check section allows, and rerun the differential vectors. Add a mutation for each branch or step the update adds. Update the header to the code you read.

## Model

1. Transcribe the state type and functions with the code's integer widths, rounding, division and order of operations. Use `UInt32` or `Int` with explicit bounds where appropriate, and `Nat` only when values cannot go negative. Keep the source function names and cite `file:line` in doc comments. Preserve any bug during transcription so the model checks the code as written.
2. State the property as a `Prop` with a `Decidable` instance. It may describe an invariant, an encoder round trip, an index bound or states the machine must never reach.
3. Write every theorem statement with `sorry` for its proof, then freeze the model with `bash <skill-dir>/scripts/lean-check.sh <absolute-project-path> --freeze Model/<Name>.lean`. This records types and definition bodies even while proofs are unfinished. The FROZEN line confirms the record, not a proof. Added axioms still fail. A later check that builds and audits the model prints `FROZEN <name>: statement changed` for a changed statement, even while proofs use `sorry`.
4. Write and evaluate a bounded exhaustive check before proving the theorem. The template's `badPairs` finds states where one step breaks the invariant; evaluating `badPairs 2 6` at top level, as the template does, prints concrete counter-examples and `#guard` fails the build while any exist. Set the bound above the code's slot count, batch size, window and other constants so it includes boundary cases. Add a `#guard` that a bounded search from the initial state reaches the states the property depends on. The template's `reachable` search requires a full window.
5. Prove one theorem per step or function for every size. Split on the guards, use `simp only [...]` to expose arithmetic, then use `omega` or `decide` for a finite type. If a proof needs a fact about the real code that the model lacks, state it as a theorem hypothesis and name it in a comment. Do not declare it as an `axiom`. Mark each helper lemma `private`; every public theorem is a property whose proof the mutations must be able to break. An unfinished proof may use `sorry`, but the Lean checker reports it as a failure. The checker also fails every declaration that rests on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`, which also rules out `native_decide`.
6. For each public theorem with hypotheses, prove on concrete values that all of them can hold at once, as `private theorem <Property>.witness` in the same file. The template does this for each of its theorems with hypotheses.

After a proof closes, print differential test vectors by evaluating them at top level, as the template does. Include boundary inputs and a spread of in-range inputs, with each input and the model's output on one line. Write a test in the target repository's own framework that calls the production function on those inputs and compares its output. A mismatch is a bug in the production code or the transcription; establish which before reporting. State how many vectors agree and the integer widths in both implementations. If the production comparison was not run, say so beside the proof verdict.

When a theorem needs a proof beyond bounded search and the host offers Lean language-server tools for goals and diagnostics, use them to shorten the loop. This plugin neither requires nor configures such a server.

## Keep the model small

Write each fact once.

- Define the bounded inputs once and filter that list for each property, instead of a new nested loop per property.
- When two proofs share steps, prove the shared fact as one lemma and use it in both.
- Keep mutations in the mutations file. The model has no flag or second definition for a planted bug.

## Check

Stay in the target repository and pass absolute paths:

```shell
bash <skill-dir>/scripts/lean-check.sh <absolute-project-path> Model/<Name>.lean
python3 <skill-dir>/scripts/mutate.py <absolute-project-path>/Model/<Name>.mutations
```

The checker enforces the `.statements` file beside each checked source. Changing a theorem type, a definition type or body (including an opaque, recursive or `partial` definition), or deleting a frozen declaration fails with its name. Adding lemmas and definitions and changing the proofs of theorems is allowed. A proof written inside a definition is part of its body. The record leaves out what Lean generates only when a proof uses it, such as `f.eq_1` and `f.induct`. Re-freeze only after the production code changes, after a production test contradicts the transcription, after reviewing a toolchain bump, or after the main thread accepts a specification correction under step 3 of the skill. Older records that lack opaque body hashes also require reviewing those definitions and explicitly re-freezing before they can pass. So do older records that list a generated lemma such as `f.eq_1`, which now reads as deleted, or a recursive definition, whose value now reads as changed. Record the evidence, the old and new guarantees, and the reason for re-freezing in the report. Records are specific to the pinned Lean toolchain. Fingerprints use structural expressions, including the module identity of private references. If two private declarations share a name in one model, give them distinct names before freezing. A project-wide check also rejects records whose source files were deleted. Named-file checks remain limited to those files. A model without a record retains the usual proof and axiom checks, so keep the records under version control. Deleting a record removes that protection.

The file name limits the Lean checker to your model, so another agent's unfinished file does not fail your check.

List plausible bugs in the mutations file, such as `<` instead of `≤`, a missing `+ 1` or a swapped argument. Write each as a `mutation <label>` line, then `-` lines that quote consecutive lines of the model exactly and occur once in it, then `+` lines that replace them. A mutation without `+` lines deletes the quoted text. The mutation runner checks each on a copy of the file and names the theorems and `#guard` lines that fail. Expect both the bounded search's `#guard` and the theorem. It rejects a mutation that stops a definition compiling or changes the statement of a theorem, example or `#guard`, such as renaming a definition that a statement names. Revise the properties behind each MISSED line.

The mutation runner checks the original file against its frozen declarations with the Lean checker before running any mutants. It uses Lean's elaborated names and source ranges to report each frozen public theorem whose proof no mutation makes fail. Structure and class projections and instance declarations are not property targets. Names remain fully qualified, including nested namespaces. A failing `#guard` or example does not cover a named theorem. The runner matches a failing guard or example to one original occurrence and compares their elaborated statements. When an edit overlaps a check, preserve the check’s text so the runner can identify a unique occurrence on both sides of the edit. A failure in a new or ambiguous check gives the mutation no verdict. Add a mutation that breaks the proof by changing the model outside the theorem, or propose a specification correction with evidence for the main thread to accept before re-freezing. A helper lemma that shows here should be `private`; a property marked `private` to hide it is a change the main thread reverts. Lean mutations take no `detects` line. For each fix commit in your row, add a mutation that restores the behaviour the code had before the fix, with the commit's short hash in its label.

A broken proof does not establish that the mutated statement is false. Even a theorem with contradictory hypotheses can have a proof that breaks when the implementation changes. Check that each theorem's hypotheses can hold together, using concrete inputs and Lean-checked witnesses where practical, and report where this was not checked. Keep proof sensitivity, hypothesis satisfiability and a checked counterexample as separate evidence. Do not claim non-vacuity or that a historical bug is ruled out from a DETECTED line alone.

The checker derives the statement a witness must prove from its property: `∃ (v1 : T1), …, ∃ (vn : Tn), H1 ∧ … ∧ Hk`, with the theorem's variables and hypotheses in binder order. It rebuilds this statement on every run, so a changed property needs a new witness. When the witness is missing or states something else, the checker prints the statement, which can be pasted as the witness's type. Only a `theorem` named `<Property>.witness` in the property's file counts; an `example`, `def` or `axiom` does not. A witness, private or public, is not a mutation-coverage property. Adding one needs no re-freeze. A mutation that breaks only a witness reads MISSED, because the witness proves chosen values, not the property. Do not make an existing property private to avoid coverage. Each check prints one WITNESS line per property:

| Status | Meaning |
| --- | --- |
| `checked` | The witness states the property's hypotheses, and Lean proved it. |
| `failed` | The witness states something else. The check exits 1 and prints the statement expected. |
| `absent` | No witness exists. The check passes; report non-vacuity as not checked. |
| `no-hypotheses` | The theorem has no hypotheses written as binders. The checker does not look inside definitions or at the variable types, so a property whose statement unfolds to an implication, or whose variable has an empty type such as `Fin 0`, also reads `no-hypotheses`. |
| `unavailable` | A variable's type uses a hypothesis's proof, or deriving the statement failed. The check passes with the reason; report non-vacuity as not checked. |

After these checks the checker replays every built module, and every project module it imports, through the Lean kernel with the pinned toolchain's `leanchecker`. The replay rejects a declaration that a command added to the environment without a kernel check, and the checker then exits 1 with `leanchecker`'s output. A pin without `leanchecker`, such as Lean 4.20.0, prints `UNAVAILABLE kernel replay` and still exits 0; report the kernel replay as not checked. This differs from a missing tool, which exits 3.

Check the reach guard as well as the absence of bad pairs. A search that cannot reach a boundary state does not establish the intended coverage.

## Report

Report only after reading the output of both commands. If either exits 3 with `UNAVAILABLE`, report "not checked" with the printed remedy; do not claim a pass or a model failure. Give:

- the file paths, both commands, the checker's PASS or FAIL line and the mutation runner's output;
- each fix commit from the row and the verdict of its mutation;
- the states required by the reach guard and the search bound;
- for each counter-example, concrete inputs to the code's function, the source line of the failing arithmetic, a unit test with those inputs and whether it fails on the production code, whether shipped callers can pass those inputs, and the proposed fix;
- the `.statements` path and any reason for re-freezing;
- for a closed proof, its assumptions, including integer widths, bounds and each theorem hypothesis;
- each theorem's WITNESS status, with `absent` and `unavailable` reported as non-vacuity not checked;
- whether the kernel replay passed or was unavailable;
- the number of differential vectors on which the model and production code agree, their integer widths, or an explicit statement that the comparison was not run.
