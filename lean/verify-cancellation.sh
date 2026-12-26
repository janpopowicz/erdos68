#!/usr/bin/env bash
# Independent of the twenty-million-bit finite denominator calculation.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
export LEAN_NUM_THREADS=2
export MATHLIB_NO_CACHE_ON_UPDATE=1
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Order/Rearrangement.olean ]; then
  nice -n 10 lake exe cache get $(sed -n 's/^public import \(Mathlib\..*\)/\1/p' Cancellation/Polynomial.lean)
fi
nice -n 10 lake build Cancellation
nice -n 10 lake env lean AuditCancellation.lean
LEAN_NUM_THREADS=1 nice -n 10 lake env leanchecker -v Cancellation
