#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
export ELAN_HOME="${ELAN_HOME:-$HOME/.local/share/left-to-solve/elan}"
export PATH="$ELAN_HOME/toolchains/leanprover--lean4---v4.37.1/bin:$PATH"

PKGS="${MATHLIB_PACKAGES:-$PWD/.lake/packages}"
MATH_PATH="$PKGS/mathlib/.lake/build/lib/lean:$PKGS/batteries/.lake/build/lib/lean:$PKGS/aesop/.lake/build/lib/lean:$PKGS/Qq/.lake/build/lib/lean:$PKGS/proofwidgets/.lake/build/lib/lean:$PKGS/importGraph/.lake/build/lib/lean:$PKGS/LeanSearchClient/.lake/build/lib/lean:$PKGS/plausible/.lake/build/lib/lean"

SLOT="${COMPILE_SLOT:-}"
MEM="${MEMGUARD:-}"
run_guarded() {
  if [ -n "$SLOT" ] && [ -n "$MEM" ]; then
    run_guarded "$@"
  else
    "$@"
  fi
}

mkdir -p build

for m in ForcedLine FourModes GridBase GridLow GridHigh GridFull MissedSimplex SmallBranch; do
  echo "[compile] $m"
  LEAN_PATH="$PWD/build:$MATH_PATH" run_guarded \
    lean -t0 -j2 -DwarningAsError=true -R src -o "build/$m.olean" "src/$m.lean"
done

echo "[audit] Audit.lean"
LEAN_PATH="$PWD/build:$MATH_PATH" run_guarded \
  lean -t0 -j2 -DwarningAsError=true Audit.lean > audit.log 2>&1

echo "[leanchecker] replaying root modules"
: > leanchecker.log
for root in ForcedLine FourModes GridFull MissedSimplex SmallBranch; do
  echo "=== leanchecker -v $root ===" >> leanchecker.log
  LEAN_PATH="$PWD/build:$MATH_PATH" leanchecker -v "$root" >> leanchecker.log 2>&1
done

echo "ALL OK"
