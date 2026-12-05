#!/bin/bash
# Copyright (c) 2026 Michael Denyer
# SPDX-License-Identifier: GPL-3.0-only
# Runs the bundled TLA+ example and its mutations, plus broken copies that the
# runner must reject, with the active TLC_ENGINE (tlc by default, or everystate).
#
# Usage: tla-models.sh
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
scripts=$ROOT/skills/formal-verify/scripts
examples=$ROOT/skills/formal-verify/examples
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# shellcheck source=tests/lib.sh
source "$ROOT/tests/lib.sh"

bash "$scripts/setup.sh" tla
# The engine as the runner names it in its lines.
checker=TLC
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then checker=everystate; fi
fired="every action $checker lists fired in some run"
TLC_HTML_REPORT="$work/report.html" bash "$scripts/tlc-matrix.sh" "$examples/tla-template/BoundedQueue.matrix" | tee "$work/healthy.out"
grep -q "^PASS BoundedQueue actions: $fired\$" "$work/healthy.out"
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then
  grep -q '<span>Engine: <code>everystate ' "$work/report.html"
else
  grep -q '<span>Engine: <code>TLC ' "$work/report.html"
fi
python3 "$scripts/mutate.py" "$examples/tla-template/BoundedQueue.mutations"
bash "$ROOT/tests/tla-mutations.sh"

cp -R "$examples/tla-template" "$work/unreachable"
sed -i.orig 's|next < consumed + Window|next < consumed + Window - 1|' "$work/unreachable/BoundedQueue.tla"
rejected bash "$scripts/tlc-matrix.sh" "$work/unreachable/BoundedQueue.matrix" | tee "$work/unreachable.out"
grep -q '^FAIL BoundedQueue reach WindowFull window=1 items=3 workers=1: the model never reaches this state$' "$work/unreachable.out"

# An action that no run can take fails a matrix whose runs all pass, and an unfired line accepts it.
cp -R "$examples/tla-template" "$work/never"
sed -i.orig -e 's|\\/ Join \\/ Done$|\\/ Join \\/ Done \\/ Never|' -e 's|^Done == |Never == next > Items /\\ UNCHANGED vars\
&|' "$work/never/BoundedQueue.tla"
printf 'spec BoundedQueue.tla\nrun small | Window=1 Items=3 Workers={w1} FailAt={}\n' > "$work/never/BoundedQueue.matrix"
rejected bash "$scripts/tlc-matrix.sh" "$work/never/BoundedQueue.matrix" | tee "$work/never.out"
grep -Eq '^FAIL BoundedQueue action Never: never fired in any run \(line [0-9]+\)$' "$work/never.out"
grep -Eq '^SUMMARY 1 of 1 runs passed, 108 distinct states in total, 1 action never fired' "$work/never.out"
echo 'unfired Never' >> "$work/never/BoundedQueue.matrix"
bash "$scripts/tlc-matrix.sh" "$work/never/BoundedQueue.matrix" | tee "$work/never.out"
grep -q "^PASS BoundedQueue actions: $fired; unfired exempts Never\$" "$work/never.out"

# The action list of a spec that extends no module loads too, and the conjuncts of an initial predicate are not actions.
mkdir "$work/bare"
printf -- "---- MODULE Bare ----\nVARIABLES x, y\nFlip == x' = ~x /\\\\ y' = y\nSpec == x = FALSE /\\\\ y = FALSE /\\\\ [][Flip]_<<x, y>>\n====\n" > "$work/bare/Bare.tla"
printf 'spec Bare.tla\nrun default |\n' > "$work/bare/Bare.matrix"
bash "$scripts/tlc-matrix.sh" "$work/bare/Bare.matrix" | tee "$work/bare.out"
grep -q "^PASS Bare actions: $fired\$" "$work/bare.out"

# A dead step never passes where an engine cannot tell it from a live one. TLC counts the steps of an INSTANCE
# together, and everystate reports only the name of steps written in Spec; the other engine fails each.
mkdir "$work/hidden"
printf -- "---- MODULE Inner ----\nVARIABLE x\nUp == x = FALSE /\\\\ x' = TRUE\nDead == x /\\\\ ~x /\\\\ x' = x\n====\n" > "$work/hidden/Inner.tla"
printf -- "---- MODULE Outer ----\nVARIABLE x\nI == INSTANCE Inner\nDown == x /\\\\ x' = FALSE\nSpec == x = FALSE /\\\\ [][I!Up \\\\/ I!Dead \\\\/ Down]_x\n====\n" > "$work/hidden/Outer.tla"
printf -- "---- MODULE Boxed ----\nVARIABLE x\nSpec == x = FALSE /\\\\ [][(x = FALSE /\\\\ x' = TRUE) \\\\/ (x /\\\\ ~x /\\\\ x' = x) \\\\/ (x /\\\\ x' = FALSE)]_x\n====\n" > "$work/hidden/Boxed.tla"
printf 'spec Outer.tla\nrun default |\n' > "$work/hidden/Outer.matrix"
printf 'spec Boxed.tla\nrun default |\n' > "$work/hidden/Boxed.matrix"
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then
  rejected bash "$scripts/tlc-matrix.sh" "$work/hidden/Outer.matrix" | tee "$work/hidden.out"
  # everystate 0.4.6 places an instance's step at its definition, and everystate's main at the INSTANCE statement.
  grep -Eq '^FAIL Outer action I!Dead: never fired in any run \(line (4 of Inner|3)\)$' "$work/hidden.out"
  bash "$scripts/tlc-matrix.sh" "$work/hidden/Boxed.matrix" | tee "$work/hidden.out"
  grep -q '^NOTE Boxed actions: not decided for each step named Action (line 3), ' "$work/hidden.out"
else
  bash "$scripts/tlc-matrix.sh" "$work/hidden/Outer.matrix" | tee "$work/hidden.out"
  grep -q '^NOTE Outer actions: not decided for the steps that TLC counts together as I!Up (line 3), ' "$work/hidden.out"
  rejected bash "$scripts/tlc-matrix.sh" "$work/hidden/Boxed.matrix" | tee "$work/hidden.out"
  grep -q '^FAIL Boxed action Action: never fired in any run (line 3)$' "$work/hidden.out"
fi

# everystate lists a quantifier over an empty set as it lists a step that starts at one. A dead step of that shape,
# which only the run with a value in F lists, is noted there and fails on TLC. Once it can fire, TLC passes, and
# everystate still notes what it lists for the empty F.
mkdir "$work/nested"
cat > "$work/nested/Nested.tla" <<'EOF'
---- MODULE Nested ----
CONSTANT F
VARIABLES on, set
Flip == on' = ~on /\ set' = set
Take(f) == \E m \in set : m = f /\ m # f /\ UNCHANGED <<on, set>>
Next == Flip \/ \E f \in F : Take(f)
Spec == on = FALSE /\ set = {TRUE} /\ [][Next]_<<on, set>>
====
EOF
printf 'spec Nested.tla\nrun empty | F={}\nrun one | F={TRUE}\n' > "$work/nested/Nested.matrix"
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then
  bash "$scripts/tlc-matrix.sh" "$work/nested/Nested.matrix" | tee "$work/nested.out"
  grep -q '^NOTE Nested actions: not decided for Next (line 6), Take (line 5), which only some runs list, ' "$work/nested.out"
  rejected grep -q '^PASS Nested actions' "$work/nested.out"
else
  rejected bash "$scripts/tlc-matrix.sh" "$work/nested/Nested.matrix" | tee "$work/nested.out"
  grep -q '^FAIL Nested action Take: never fired in any run (line 5)$' "$work/nested.out"
fi
sed -i.orig 's/m = f \/\\ m # f/m = f/' "$work/nested/Nested.tla"
bash "$scripts/tlc-matrix.sh" "$work/nested/Nested.matrix" | tee "$work/nested.out"
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then
  grep -q '^NOTE Nested actions: not decided for Next (line 6), which only some runs list, ' "$work/nested.out"
else
  grep -q "^PASS Nested actions: $fired\$" "$work/nested.out"
fi
# A set empty for only some values of an outer quantifier leaves a step that cannot fire in every run. everystate
# fails it and says to check with TLC, which lists no such step and passes.
cat > "$work/nested/Triangle.tla" <<'EOF'
---- MODULE Triangle ----
EXTENDS Naturals
VARIABLE a
Swap(i, j) == a[j] > a[i] /\ a' = [a EXCEPT ![i] = a[j], ![j] = a[i]]
Tick == a' = a
Next == Tick \/ \E i \in 1..3 : \E j \in 1..(i-1) : Swap(i, j)
Spec == a = [i \in 1..3 |-> 3 - i] /\ [][Next]_a
====
EOF
printf 'spec Triangle.tla\nrun default |\n' > "$work/nested/Triangle.matrix"
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then
  rejected bash "$scripts/tlc-matrix.sh" "$work/nested/Triangle.matrix" | tee "$work/nested.out"
  grep -q '^FAIL Triangle action Next: never fired in any run (line 6); .*, so check with TLC_ENGINE=tlc if this set can be empty$' "$work/nested.out"
else
  bash "$scripts/tlc-matrix.sh" "$work/nested/Triangle.matrix" | tee "$work/nested.out"
  grep -q "^PASS Triangle actions: $fired\$" "$work/nested.out"
fi
# everystate names a body written under the quantifier as it names what it lists for the empty set.
cat > "$work/nested/Body.tla" <<'EOF'
---- MODULE Body ----
CONSTANT F
VARIABLE on
Flip == on' = ~on
Next == Flip \/ \E f \in F : on = f /\ on' = ~on
Spec == on = FALSE /\ [][Next]_on
====
EOF
printf 'spec Body.tla\nrun empty | F={}\nrun one | F={TRUE}\n' > "$work/nested/Body.matrix"
bash "$scripts/tlc-matrix.sh" "$work/nested/Body.matrix" | tee "$work/nested.out"
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then
  grep -q '^NOTE Body actions: not decided for each step named Next (line 5), ' "$work/nested.out"
else
  grep -q "^PASS Body actions: $fired\$" "$work/nested.out"
fi
# The quantifier that i=1 leaves empty is in both runs, and accepting it must not pass the dead Drop under it.
cat > "$work/nested/Waived.tla" <<'EOF'
---- MODULE Waived ----
EXTENDS Naturals
CONSTANT N
VARIABLE a
Tick == a' = a
Drop(i, j) == \E k \in {a} : k # k /\ a' = a
Next == Tick \/ \E i \in 1..N : \E j \in 1..(i-1) : Drop(i, j)
Spec == a = 0 /\ [][Next]_a
====
EOF
printf 'spec Waived.tla\nunfired Next\nrun small | N=1\nrun big | N=2\n' > "$work/nested/Waived.matrix"
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then
  bash "$scripts/tlc-matrix.sh" "$work/nested/Waived.matrix" | tee "$work/nested.out"
  grep -q '^NOTE Waived actions: not decided for Drop (line 6), which only some runs list, ' "$work/nested.out"
else
  rejected bash "$scripts/tlc-matrix.sh" "$work/nested/Waived.matrix" | tee "$work/nested.out"
  grep -q '^FAIL Waived action Drop: never fired in any run (line 6)$' "$work/nested.out"
fi
# everystate places a step written in Spec in its own root module. Here Top's Spec names a formula of Base, and
# Other.tla, which Top does not extend, defines a Spec too.
mkdir "$work/spec"
cat > "$work/spec/Base.tla" <<'EOF'
---- MODULE Base ----
CONSTANT F
VARIABLES on, set
Flip == on' = ~on /\ set' = set
Take(f) == \E m \in set : m = f /\ UNCHANGED <<on, set>>
Safety == on = FALSE /\ set = {TRUE} /\ [][Flip \/ \E f \in F : Take(f)]_<<on, set>>
====
EOF
printf -- '---- MODULE Top ----\nEXTENDS Base\nSpec == Safety\n====\n' > "$work/spec/Top.tla"
printf -- "---- MODULE Other ----\nVARIABLE x\nSpec == x = 0 /\\\\ [][x' = x]_x\n====\n" > "$work/spec/Other.tla"
printf 'spec Top.tla\nrun empty | F={}\nrun one | F={TRUE}\n' > "$work/spec/Top.matrix"
bash "$scripts/tlc-matrix.sh" "$work/spec/Top.matrix" | tee "$work/spec.out"
if [ "${TLC_ENGINE:-tlc}" = "everystate" ]; then
  grep -q '^NOTE Top actions: not decided for Action (line 6 of Base), which only some runs list, ' "$work/spec.out"
else
  grep -q "^PASS Top actions: $fired\$" "$work/spec.out"
fi

cp -R "$examples/tla-template" "$work/tla"
sed -i.orig 's|next < consumed + Window|next <= consumed + Window|' "$work/tla/BoundedQueue.tla"
rejected bash "$scripts/tlc-matrix.sh" "$work/tla/BoundedQueue.matrix" window=1 | tee "$work/tla.out"
grep -q "Invariant InWindow is violated" "$work/tla.out"
grep -Eq '^--- state 2: Claim(\([^)]*\))?$' "$work/tla.out"

# A mutation that no property detects, and a property that no mutation targets.
cp -R "$examples/tla-template" "$work/tla-missed"
printf 'mutation reorder a sum\ndetects InWindow\n- next < consumed + Window\n+ next < Window + consumed\n' > "$work/tla-missed/BoundedQueue.mutations"
rejected python3 "$scripts/mutate.py" "$work/tla-missed/BoundedQueue.mutations" | tee "$work/tla.out"
grep -q "^MISSED reorder a sum$" "$work/tla.out"
grep -q "^UNCOVERED AllConsumed$" "$work/tla.out"
