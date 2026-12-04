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
TLC_HTML_REPORT="$work/report.html" bash "$scripts/tlc-matrix.sh" "$examples/tla-template/BoundedQueue.matrix" | tee "$work/healthy.out"
grep -q '^PASS BoundedQueue actions: every action fired in some run$' "$work/healthy.out"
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
grep -q '^PASS BoundedQueue actions: every action fired in some run; unfired exempts Never$' "$work/never.out"

# The action list of a spec that extends no module loads too.
mkdir "$work/bare"
printf -- "---- MODULE Bare ----\nVARIABLE x\nFlip == x' = ~x\nSpec == x = FALSE /\\\\ [][Flip]_x\n====\n" > "$work/bare/Bare.tla"
printf 'spec Bare.tla\nrun default |\n' > "$work/bare/Bare.matrix"
bash "$scripts/tlc-matrix.sh" "$work/bare/Bare.matrix" | tee "$work/bare.out"
grep -q '^PASS Bare actions: every action fired in some run$' "$work/bare.out"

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
