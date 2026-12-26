#!/usr/bin/env bash
# No large numerical certificates are needed for these theorems.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
export LEAN_NUM_THREADS=2
export MATHLIB_NO_CACHE_ON_UPDATE=1
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Chebyshev.olean ] ||
   [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Complex/ExponentialBounds.olean ]; then
  mapfile -t deps < <(sed -n 's/^public import \(Mathlib\..*\)/\1/p' \
    Obstruction/*.lean Erdos68/{Raw,Series}.lean | sort -u)
  nice -n 10 lake exe cache get "${deps[@]}"
fi
nice -n 10 lake build Obstruction
nice -n 10 lake env lean AuditObstruction.lean
LEAN_NUM_THREADS=1 nice -n 10 lake env leanchecker -v Obstruction
