#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Use the pinned Lake project unless Lean and Mathlib are already on the path.
if [[ "${1:-}" != "--env" ]]; then
  if [[ ! -f lake-manifest.json ]]; then
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  fi
  if [[ "${USE_LOCAL_MATHLIB:-0}" != 1 ]]; then
    lake exe cache get Mathlib.Data.Nat.Factorization.PrimePow Mathlib.Data.Nat.Log \
      Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring \
      Mathlib.Tactic.Positivity Mathlib.Tactic.IntervalCases
  fi
  exec lake env bash ./check.sh --env
fi

version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.19.0,"* ]] || { echo "Expected Lean 4.19.0" >&2; exit 1; }
lean -o A357604.olean A357604.lean
lean --run Replay.lean A357604.olean
