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

cp "$ROOT"/tests/fixtures/tla-transaction-capacity/* "$work/"
rejected bash "$scripts/tlc-matrix.sh" "$work/Capacity.matrix" | tee "$work/split.out"
grep -q 'Invariant WithinCapacity is violated' "$work/split.out"
grep -q 'rows = {1, 2}' "$work/split.out"

# The wrong atomic abstraction passes the same property by removing the interleaving.
sed 's|^Next ==.*|Next == (\\E c \\in Clients: Atomic(c)) \\/ UNCHANGED vars|' \
  "$ROOT/tests/fixtures/tla-transaction-capacity/Capacity.tla" > "$work/Capacity.tla"
bash "$scripts/tlc-matrix.sh" "$work/Capacity.matrix"

# A genuinely serialized commit that rechecks the whole predicate prevents the violation.
sed 's/c \\notin rows/Cardinality(rows) < Limit/' \
  "$ROOT/tests/fixtures/tla-transaction-capacity/Capacity.tla" > "$work/Capacity.tla"
bash "$scripts/tlc-matrix.sh" "$work/Capacity.matrix"
echo 'ok: the empty-predicate race is exposed, hidden by collapse, and prevented by a full predicate guard'
