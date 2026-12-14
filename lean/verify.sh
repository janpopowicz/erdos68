#!/usr/bin/env bash
# Requires elan with lake on PATH. The toolchain and mathlib revision are pinned.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
export LEAN_NUM_THREADS=2
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecificLimits/Basic.olean ]; then
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  nice -n 10 lake exe cache get $(sed -n 's/^public import \(Mathlib\..*\)/\1/p' Erdos68/Series.lean)
fi
# Compile separately to prevent launching several memory-heavy arithmetic jobs together.
nice -n 10 lake build Erdos68.Farey Erdos68.Find
nice -n 10 lake build Erdos68.Head
for source in Erdos68/Range*.lean; do
  module="${source%.lean}"
  nice -n 10 lake build "${module/\//.}"
done
nice -n 10 lake build Erdos68
nice -n 10 lake env lean Audit.lean
