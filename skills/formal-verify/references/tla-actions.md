# TLA+ actions that never fire

How the matrix runner judges that each action of a spec fired. The [TLA+ helpers](tla-helpers.md) give the lines it prints.

- After the runs, the runner lists the actions of each passing run of a spec, then explores those that list an action not yet seen to fire, smallest first and without checks.
- An action is a step the engine splits `Next` into, named after the operator around it: often `Next` for one written inline, and `Action` for one written in `Spec`. An operator applied to several arguments is one action. Neither engine splits a disjunction under a conjunct, as in `g /\ (A \/ B)`, or under `\E` over a set that depends on a variable, so a dead `A` there goes unseen, as does a dead branch of an `IF` or `CASE`.
- A `NOTE` line replaces `PASS` where a step fired but the engine cannot tell it from another. TLC judges each step by its place, but counts all the steps an `INSTANCE` brings in as one. everystate reports only names, so it cannot tell apart steps that share one.
- everystate lists a quantifier over an empty set as it lists a step that starts at one. A step of that shape that only some runs list and that never fires gets a `NOTE`, so a healthy spec with a quantifier empty in only some runs gets one too. Over a set that every run leaves empty, everystate prints `FAIL` or the shared-name `NOTE`, and TLC does not list it. everystate also fails a quantifier that is empty for only some values of an outer one, as `\E j \in 1..(i-1)`, which TLC passes: use a fixed set and a guard. A `FAIL` for a step at a quantifier says to check with TLC if the set can be empty.
- everystate builds the state graph in memory for this, so it explores only runs of up to 500,000 states. A `NOTE` line names what it left undecided.
