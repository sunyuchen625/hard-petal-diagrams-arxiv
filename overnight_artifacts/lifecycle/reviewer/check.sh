#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH
export TMPDIR="${TMPDIR:-/tmp}" PYTHONDONTWRITEBYTECODE=1
test -d "$TMPDIR" && test -w "$TMPDIR"
TMPDIR=$(cd "$TMPDIR" && pwd -P)
export TMPDIR
sha256sum --quiet --strict -c SHA256SUMS
checks=overnight_artifacts/lifecycle/checks
python3 -I -c 'import sys; assert __debug__ and sys.version_info >= (3,10)'
case "${1:-short}" in
  short)
    for x in peaks inflation shields figures; do
      python3 -I "scripts/verify_overnight_$x.py"
    done
    ;;
  finite|all)
    p=(scripts/verify_*.py)
    test "${#p[@]}" = 16
    for x in "${p[@]}" "$checks"/{block_colors,contraction,extension,extra_examples}.py; do
      echo "Running $x"
      python3 -I "$x"
    done
    ;;
  formal) ;;
  *) echo 'Use short, finite, formal or all.' >&2; exit 2;;
esac
if [[ "${1:-short}" == formal || "${1:-short}" == all ]]; then
  test -d "$MATHLIB4_DIR"
  test ! -e lean/.lake/build && test ! -L lean/.lake/build || {
    echo 'Start from a fresh extraction without a project build.' >&2
    exit 1
  }
  MATHLIB4_DIR=$(cd "$MATHLIB4_DIR" && pwd)
  export MATHLIB4_DIR
  prefix=$(cd lean && lean --print-prefix)
  export PATH="$prefix/bin:$PATH"
  run=$(mktemp -d)
  (cd lean && lake build && lake env lean -j1 HardPetal/Main.lean && lake env leanchecker --fresh --verbose HardPetal) \
    2>&1 | tee "$run/core.log"
  grep -Fq 'replaying HardPetal with --fresh' "$run/core.log"
  bash lean/HardPetalProofs/verify.sh "$MATHLIB4_DIR" 2>&1 | tee "$run/extensions.log"
  scratch=$(grep -E '^/.*/hard-petal-verify\.[[:alnum:]]+$' "$run/extensions.log" | tail -n1)
  test -f "$scratch/TripleTheorem.olean"
  python3 -I "$checks/lean_audit.py" "$scratch" "$run/decls"
  project="$PWD/lean/.lake/build/lib/lean"
  math=$(cd "$MATHLIB4_DIR" && lake env printenv LEAN_PATH)
  (
    export LEAN_PATH="$scratch:$project:$math"
    cd "$scratch"
    grep '^import ' AllDeclarations.lean > KnotAudit.lean
    test "$(wc -l <KnotAudit.lean)" -eq 141
    lean -j1 -o KnotAudit.olean KnotAudit.lean
    leanchecker --fresh --verbose KnotAudit
  ) 2>&1 | tee "$run/combined-checker.log"
  grep -Fq 'replaying KnotAudit with --fresh' "$run/combined-checker.log"
  python3 -I "$checks/extra_proofs.py" "$scratch" "$run/extras" | tee "$run/extra-proofs.log"
  grep -Fq '[OK] All 140+29 proof imports and additional declarations checked.' "$run/extra-proofs.log"
  bash overnight_artifacts/lifecycle/research/layers/run.sh 2>&1 | tee "$run/layers.log"
  grep -Fq '[OK] 934491 records, five layers, three exact sorted sequences agree.' "$run/layers.log"
  sha256sum --quiet --strict -c SHA256SUMS
  echo "Proof inventory $run"
fi
echo "[OK] ${1:-short}"
