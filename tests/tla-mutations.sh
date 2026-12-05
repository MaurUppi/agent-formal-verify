#!/bin/bash
# Copyright (c) 2026 Michael Denyer
# SPDX-License-Identifier: GPL-3.0-only
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
scripts=$ROOT/skills/formal-verify/scripts
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# shellcheck source=tests/lib.sh
source "$ROOT/tests/lib.sh"

missed() {
  local out
  out=$(rejected python3 "$scripts/mutate.py" "$work/$1.mutations")
  printf '%s\n' "$out"
  grep -q '^MISSED ' <<< "$out"
}

cat > "$work/Scope.tla" <<'MODEL'
---- MODULE Scope ----
CONSTANT Large
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Within == x = 0 \/ Large
====
MODEL
cat > "$work/Scope.mutations" <<'MUTATIONS'
mutation change initial value
detects Within
- Init == x = 0
+ Init == x = 1
MUTATIONS
cat > "$work/Scope.matrix" <<'MATRIX'
spec Scope.tla
run small | Large=FALSE
check INVARIANT Within
run large | Large=TRUE
MATRIX
missed Scope
cat > "$work/Scope.matrix" <<'MATRIX'
spec Scope.tla
check INVARIANT Within
run large | Large=TRUE
spec ./Scope.tla
run small | Large=FALSE
MATRIX
missed Scope

cat > "$work/Scope.matrix" <<'MATRIX'
spec Scope.tla
run shared small | Large=FALSE
spec ./Scope.tla
reach Within | shared
run shared large | Large=TRUE
MATRIX
cat > "$work/Scope.mutations" <<'MUTATIONS'
mutation miss the state only in the first section
detects reach:Within
- Init == x = 0
+ Init == x = 1
MUTATIONS
missed Scope

cat > "$work/Stall.tla" <<'MODEL'
---- MODULE Stall ----
VARIABLE x
Init == x = 0
Advance == x = 0 /\ x' = 1
Done == x = 1 /\ UNCHANGED x
Next == Advance \/ Done
Spec == Init /\ [][Next]_x /\ WF_x(Advance)
Arrived == <>(x = 1)
NoSkip == [][x' = 1]_x
====
MODEL
cat > "$work/Stall.matrix" <<'MATRIX'
spec Stall.tla
check PROPERTY Arrived
run default |
MATRIX
cat > "$work/Stall.mutations" <<'MUTATIONS'
mutation stop after arriving
detects Arrived
- Done == x = 1
+ Done == x = 2
MUTATIONS
missed Stall
cat > "$work/Stall.mutations" <<'MUTATIONS'
mutation stop before arriving
detects Arrived
- Advance == x = 0
+ Advance == x = 2
MUTATIONS
python3 "$scripts/mutate.py" "$work/Stall.mutations" | tee "$work/detected.out"
grep -Eq "^DETECTED stop before arriving: Arrived fails in run 'default' \(Temporal (properties were|property Arrived was) violated\)$" "$work/detected.out"
cat > "$work/Stall.matrix" <<'MATRIX'
spec Stall.tla
check PROPERTY NoSkip
run default |
MATRIX
cat > "$work/Stall.mutations" <<'MUTATIONS'
mutation advance past goal
detects NoSkip
- Advance == x = 0 /\ x' = 1
+ Advance == x = 0 /\ x' = 2
MUTATIONS
python3 "$scripts/mutate.py" "$work/Stall.mutations" | tee "$work/action.out"
grep -q "^DETECTED advance past goal: NoSkip fails in run 'default' (Action property NoSkip is violated)$" "$work/action.out"

# A harmless edit cannot claim an existing invariant failure or an already absent reach witness.
cat > "$work/Scope.mutations" <<'MUTATIONS'
mutation parenthesize initial value
detects Within
- Init == x = 0
+ Init == x = (0)
MUTATIONS
sed -i.orig 's/Within == x = 0/Within == x = 1/' "$work/Scope.tla"
for detector in Within reach:Within; do
  if [ "$detector" = Within ]; then
    check='check INVARIANT Within'
  else
    check='reach Within | small'
    sed -i.orig 's/detects Within/detects reach:Within/' "$work/Scope.mutations"
  fi
  printf 'spec Scope.tla\n%s\nrun small | Large=FALSE\n' "$check" > "$work/Scope.matrix"
  rejected python3 "$scripts/mutate.py" "$work/Scope.mutations" > "$work/original.out"
  grep -q "unmutated.*$detector" "$work/original.out"
done

# The engine honours a symmetry line: three interchangeable processes give 8 states, or 4 under symmetry,
# and the reach check and the mutation keep their verdicts under it.
cat > "$work/Tokens.tla" <<'MODEL'
---- MODULE Tokens ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Procs
VARIABLES done, count
vars == <<done, count>>
Init == done = {} /\ count = 0
Finish(p) == p \notin done /\ done' = done \cup {p} /\ count' = count + 1
Next == (\E p \in Procs : Finish(p)) \/ (done = Procs /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Counted == count = Cardinality(done)
AllDone == done = Procs
Perms == Permutations(Procs)
====
MODEL
cat > "$work/Tokens.mutations" <<'MUTATIONS'
mutation count a finish twice
detects Counted
- count' = count + 1
+ count' = count + 2
MUTATIONS
for symmetry in "" "symmetry Perms"; do
  states=$([ -n "$symmetry" ] && echo 4 || echo 8)
  under=${symmetry:+ under symmetry Perms}
  printf 'spec Tokens.tla\n%s\ncheck INVARIANT Counted\nreach AllDone | three\nrun three | Procs={p1,p2,p3}\n' "$symmetry" > "$work/Tokens.matrix"
  bash "$scripts/tlc-matrix.sh" "$work/Tokens.matrix" | tee "$work/tokens.out"
  grep -Eq "^PASS Tokens three $states distinct states found$under in [0-9]+\.[0-9]s$" "$work/tokens.out"
  grep -q "^PASS Tokens reach AllDone three$under: shortest trace 4 states (3 transitions)$" "$work/tokens.out"
  python3 "$scripts/mutate.py" "$work/Tokens.mutations" | tee "$work/tokens.out"
  grep -q "^DETECTED count a finish twice: Counted fails in run 'three'$under (Invariant Counted is violated)$" "$work/tokens.out"
done
