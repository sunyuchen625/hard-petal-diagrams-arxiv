#!/usr/bin/env bash
# Run in a disposable checkout. Rebuilds PDFs and the review diff.
# MATHLIB4_DIR, BIRKJOUR_CLS and VERAPDF point to the pinned dependencies.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PATH="$HOME/.elan/bin:$PATH:/opt/homebrew/bin:/Library/TeX/texbin"
export PYTHONDONTWRITEBYTECODE=1
TMPDIR=$(cd "${TMPDIR:-/tmp}" && pwd -P)
test -w "$TMPDIR"
export TMPDIR
unset LEAN_PATH LEAN_SRC_PATH
cd "$(git rev-parse --show-toplevel)"
checks=overnight_artifacts/lifecycle/checks
out=${GATE_LOG_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/hard-petal-gate.XXXXXXXX")}
mkdir -p "$out"
out=$(cd "$out" && pwd)
if [[ -e lean/.lake/build || -L lean/.lake/build ]]; then
  echo '[FAIL] Run the gate in a disposable checkout without a previous project build.' >&2
  exit 1
fi
test ! -e "$out/inputs.sha256"
export BASE_TAG="${BASE_TAG:-39faee44fa77212e5dad9484d391022c863cf753}"
test "$(git rev-parse "$BASE_TAG^{commit}")" = 39faee44fa77212e5dad9484d391022c863cf753
test -d "${MATHLIB4_DIR:?Supply the built mathlib4 v4.36.0 checkout}"
test -s "${BIRKJOUR_CLS:?Supply birkjour.cls from the Springer journal package}"
test -x "${VERAPDF:?Supply the veraPDF command line executable}"
export MATHLIB4_DIR="$(cd "$MATHLIB4_DIR" && pwd)"
trap 'echo "[FAIL] Gate line $LINENO at $(date -u), see $out" >&2' ERR
lean_prefix=$(cd lean && lean --print-prefix)
test -x "$lean_prefix/bin/leanchecker"
export PATH="$lean_prefix/bin:$PATH"
echo "Full verification at $(date -u) in $(git rev-parse HEAD)"
echo "Output folder $out"
for command in git lean lake leanchecker python3 g++ pdflatex xelatex lualatex java bibtex kpsewhich latexmk \
               pdfinfo pdftotext pdffonts pdftoppm latexdiff; do
  command -v "$command"
done
"$VERAPDF" --version
python3 -I -c 'import pymupdf, PIL, pdfminer, pypdf, sys; assert __debug__; print(sys.version)'
(cd lean && lean --version && lake --version)
git -C "$MATHLIB4_DIR" rev-parse HEAD
pys=(scripts/verify_all.py scripts/verify_small_n.py scripts/verify_overnight_*.py)
for unit in all small_n overnight_{census,chords,cover,doubling,escape,figures,frequency,inflation,local,manuscript,marked,peaks,petaluma,shields}; do
  test -s "scripts/verify_$unit.py"
done
test "${#pys[@]}" -ge 16

echo '[Gate 1] All project sources, toolchain and native-decision inventory'
python3 -I "$checks/inventory.py" start "$out"
python3 -I "$checks/registry.py" | tee "$out/registry.log"
python3 -I "$checks/lean_audit.py" lean "$out/decls" --sources-only
if grep -rnE '^\s*[^-].*\b(sorry|admit)\b|\b(sorry|admit)\b' lean/HardPetal lean/HardPetalProofs --include='*.lean' >"$out/tokens.log"; then
  cat "$out/tokens.log"
else
  test "$?" -eq 1
fi
if grep -vE ':\s*--' "$out/tokens.log"; then
  echo "[FAIL] Found sorry/admit in Lean files!"
  exit 1
else
  test "$?" -eq 1
fi
echo '[PASS] Zero sorry/admit in Lean sources.'

echo "[Gate 2] Lake, Main and replay from a fresh kernel $(date -u)"
(time (cd lean && lake build && lake env lean -j1 HardPetal/Main.lean)) 2>&1 | tee "$out/core.log"
(time (cd lean && lake env leanchecker --fresh --verbose HardPetal)) 2>&1 | tee "$out/checker.log"
grep -Fq 'replaying HardPetal with --fresh' "$out/checker.log"

echo "[Gate 3] All extension modules in a fresh scratch directory $(date -u)"
(time ./lean/HardPetalProofs/verify.sh "$MATHLIB4_DIR") 2>&1 | tee "$out/extensions.log"
scratch=$(grep -E '^/.*/hard-petal-verify\.[[:alnum:]]+$' "$out/extensions.log" | tail -n1)
test -d "$scratch"
test -s "$scratch/BlockTheorem.olean"
test -s "$scratch/ShieldTheorem.olean"
test -s "$scratch/TripleTheorem.olean"
test -s "$scratch/RibbonFaces.olean"
test -s "$scratch/ConeIsotopy.olean"
time python3 -I "$checks/lean_audit.py" "$scratch" "$out/decls" | tee "$out/declarations.log"
if grep -nE 'sorryAx|ofReduceBool|trustCompiler' "$out/decls/axioms.log"; then exit 1; else test "$?" -eq 1; fi
# Replay all imported modules together. Exclude the command that printed
# the audit inventory. Keeping only imports makes the replay independent
# of the metaprogram used for transitive axiom reporting.
(
  project="$PWD/lean/.lake/build/lib/lean"
  math=$(cd "$MATHLIB4_DIR" && lake env printenv LEAN_PATH)
  export LEAN_PATH="$scratch:$project:$math"
  cd "$scratch"
  grep '^import ' AllDeclarations.lean > KnotAudit.lean
  grep -v '^import Triple' KnotAudit.lean > audit137.txt
  test "$(grep -cv '^import Shield' audit137.txt)" -eq 127
  test "$(wc -l <audit137.txt)" -eq 138
  test "$(grep -c '^import Triple' KnotAudit.lean)" -eq 3
  test "$(wc -l <KnotAudit.lean)" -eq 141
  time lean -j1 -o KnotAudit.olean KnotAudit.lean
  time leanchecker --fresh --verbose KnotAudit
) 2>&1 | tee "$out/combined-checker.log"
grep -Fq 'replaying KnotAudit with --fresh' "$out/combined-checker.log"
cp "$scratch/KnotAudit.lean" "$out/"
echo "[Gate 3b] Fixed-cut and finite probability proofs, ten controls and joint replay $(date -u)"
time python3 -I -u "$checks/extra_proofs.py" "$scratch" "$out/extras" | tee "$out/extra-proofs.log"
grep -Fq '[OK] All 140+29 proof imports and additional declarations checked.' "$out/extra-proofs.log"
grep -Fq '[OK] Contract calls before and after 2 premise, 4 proof and 4 import controls.' "$out/extra-proofs.log"
test "$(grep -c '^\[REJECTED\]' "$out/extra-proofs.log")" -eq 10
test "$(wc -l < "$out/extras/CompletePetalAudit.lean")" -eq 170
cmp "$checks/extra-declarations.tsv" "$out/extras/declarations.tsv"
cmp "$checks/extra_contracts.lean.in" "$out/extras/Contracts.lean"
echo "[PASS] Source, declarations, axiom inventories and combined replay verified."

echo "[Gate 4] All original checks, all four C++ enumerations and the new tests $(date -u)"
for py in "${pys[@]}" "$checks/contraction.py" "$checks/extension.py" "$checks/block_colors.py" "$checks/extra_examples.py"; do
  echo "python3 -I $py"
  test -s "$py"
  time python3 -I "$py" | tee "$out/${py##*/}.log"
done
time python3 -I "$checks/mutations.py" "$scratch" | tee "$out/mutations.log"
grep -Fq '[OK] 38 rejection tests with positive controls, 37 distinct edits.' "$out/mutations.log"

echo "[Gate 4b] Compare the 934491 layer records in Lean, Python and C++ $(date -u)"
(time bash overnight_artifacts/lifecycle/research/layers/run.sh) 2>&1 | tee "$out/layers.log"
grep -Fq '[OK] 934491 records, five layers, three exact sorted sequences agree.' "$out/layers.log"
grep -Fq 'Six rejection controls including a valid equal-count substitution passed' "$out/layers.log"
echo "[Gate 4c] Reproduce the referee archive byte for byte $(date -u)"
review=overnight_artifacts/lifecycle/reviewer
python3 -I "$review/pack.py" "$out/petal-review.zip" | tee "$out/reviewer.log"
cmp "$review/petal-review.zip" "$out/petal-review.zip"
(cd "$review" && sha256sum --strict -c petal-review.zip.sha256)
echo "[Gate 5] Rebuild both English documents $(date -u)"
(cd paper && latexmk -g -pdf -interaction=nonstopmode -halt-on-error main.tex supplement.tex) \
  >"$out/en.log" 2>&1
for logf in paper/main.log paper/supplement.log; do
  test -s "$logf"
  if grep -nE 'Undefined control sequence|Reference .* undefined|Citation .* undefined|[Mm]ultiply[- ]defined|There were undefined references' "$logf"; then
    echo "[FAIL] Unresolved LaTeX warnings/errors in $logf"
    exit 1
  else
    test "$?" -eq 1
  fi
done

echo "[Gate 6] Chinese edition, intake files, extraction, captions, images and page budget $(date -u)"
(cd paper/zh && latexmk -g -xelatex -interaction=nonstopmode -halt-on-error main.tex supplement.tex) \
  >"$out/zh.log" 2>&1
python3 -I scripts/embed_gb1.py | tee "$out/gb1.log"
(cd submission && latexmk -g -pdf -interaction=nonstopmode -halt-on-error initial-cover-letter.tex title-page-and-declarations.tex) \
  >"$out/intake.log" 2>&1
python3 -I "$checks/alignment.py" | tee "$out/alignment.log"
python3 -I "$checks/citation_tests.py" | tee "$out/citation-tests.log"
grep -Fq '[OK] 6 citation rejection tests with restored controls.' "$out/citation-tests.log"
python3 -I "$checks/pdf_qa.py" | tee "$out/pdf.log"
python3 -I "$checks/print_art.py" "$out/art" | tee "$out/print.log"
python3 -I "$checks/packages.py" "$out/packages" --same-engine | tee "$out/packages.log"
python3 -I "$checks/merge.py" "$out/merge" | tee "$out/merge.log"
cp "$out/merge/"{en,zh}-combined.pdf overnight_artifacts/lifecycle/visual/
time python3 -I "$checks/accessible.py" "$out/accessible" | tee "$out/accessible.log"
python3 -I "$checks/budget.py" "$BIRKJOUR_CLS" overnight_artifacts/lifecycle/visual/options \
  "$out/budget" | tee "$out/budget.log"

echo "[Gate 7] latexdiff against $BASE_TAG $(date -u)"
bash "$checks/diff.sh" >"$out/diff.log" 2>&1
for key in main supplement; do
  test -s "overnight_artifacts/diff/diff_$key.pdf"
  pdfinfo "overnight_artifacts/diff/diff_$key.pdf" | grep Pages
done

echo "[Gate 8] Preserve the two historical reports and check all eight current reports"
for doc in 01_AUDIT_REPORT 02_VERIFICATION_LOG 01_LIFECYCLE_AUDIT \
           02_INNOVATION_AND_OPEN_PROBLEMS 03_VERIFICATION_LOG 04_VISUAL_AND_PROSE_PLAN \
           05_MEDJM_ACCEPTANCE_STRATEGY REJECTED_PROPOSALS BLOCKERS_FOR_HUMAN MORNING_REPORT; do
  test -s "overnight_artifacts/$doc.md"
done
test -s overnight_artifacts/lifecycle/REVIEW_LEDGER.md
python3 -I "$checks/inventory.py" seal "$out"
python3 -I "$checks/inventory.py" finish "$out"
echo "Finished at $(date -u)"
echo "ALL VERIFICATION GATES PASSED!"
