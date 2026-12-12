#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:/Library/TeX/texbin:$PATH"

# 用法: BASE_TAG=baseline-pre-astra-... MATHLIB4_DIR=/path/to/mathlib4 bash scripts/verify_overnight_gate.sh
REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

FAIL=0
echo "=========================================="
echo "  OVER-NIGHT HARD VERIFICATION GATE"
echo "=========================================="

# 1. 严禁在 Lean 代码中留下 sorry / admit（忽略纯行注释）
echo "[Gate 1] Checking Lean sources for sorry/admit..."
if grep -rnE '^\s*[^-].*\b(sorry|admit)\b|\b(sorry|admit)\b' lean/HardPetal lean/HardPetalProofs --include='*.lean' \
  | grep -vE ':\s*--' ; then
  echo "[FAIL] Found sorry/admit in Lean files!"
  FAIL=1
else
  echo "[PASS] Zero sorry/admit in Lean sources."
fi

# 2. 编译并验证基础 Lean 工程
echo "[Gate 2] Building lean/HardPetal..."
if (cd lean && lake build && lake env lean HardPetal/Main.lean); then
  echo "[PASS] lean/HardPetal verified."
else
  echo "[FAIL] lean/HardPetal build/check failed!"
  FAIL=1
fi

# 3. 验证几何 Lean 证明（若提供 MATHLIB4_DIR）
echo "[Gate 3] Verifying lean/HardPetalProofs..."
if [[ -n "${MATHLIB4_DIR:-}" && -d "${MATHLIB4_DIR}" ]]; then
  if ./lean/HardPetalProofs/verify.sh "$MATHLIB4_DIR"; then
    echo "[PASS] lean/HardPetalProofs verified."
  else
    echo "[FAIL] lean/HardPetalProofs failed!"
    FAIL=1
  fi
else
  echo "[WARN] MATHLIB4_DIR not set; skipped HardPetalProofs. Must be flagged in MORNING_REPORT.md."
fi

# 4. 运行原有及新增的 Python 独立核验脚本（强制开启断言，禁用 -O）
echo "[Gate 4] Running Python verification scripts..."
for py in scripts/verify_all.py scripts/verify_small_n.py scripts/verify_overnight_*.py; do
  [[ -e "$py" ]] || continue
  echo "  -> python3 -I $py"
  if ! python3 -I "$py"; then
    echo "[FAIL] Script failed: $py"
    FAIL=1
  fi
done
echo "[PASS] Python verification suite finished."

# 5. 编译英文主文与补充材料，并扫描致命 LaTeX 日志警告
echo "[Gate 5] Compiling paper/main.tex & paper/supplement.tex..."
if (cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex supplement.tex >/dev/null); then
  for logf in paper/main.log paper/supplement.log; do
    if grep -nE 'Undefined control sequence|Reference .* undefined|Citation .* undefined|Multiply defined|There were undefined references' "$logf"; then
      echo "[FAIL] Unresolved LaTeX warnings/errors in $logf"
      FAIL=1
    fi
  done
  echo "[PASS] English paper & supplement compiled cleanly."
else
  echo "[FAIL] English LaTeX compilation failed!"
  FAIL=1
fi

# 6. 编译中文版（如修改过 paper/zh）与投稿包（如修改过 submission）
echo "[Gate 6] Compiling Chinese edition & submission package..."
if (cd paper/zh && latexmk -xelatex -interaction=nonstopmode -halt-on-error main.tex supplement.tex >/dev/null); then
  echo "[PASS] paper/zh compiled cleanly."
else
  echo "[FAIL] paper/zh compilation failed!"
  FAIL=1
fi

if (cd submission && latexmk -pdf -interaction=nonstopmode -halt-on-error initial-cover-letter.tex title-page-and-declarations.tex >/dev/null); then
  echo "[PASS] submission package compiled cleanly."
else
  echo "[FAIL] submission package compilation failed!"
  FAIL=1
fi

# 7. 自动生成 latexdiff 供晨起人工验收（若提供 BASE_TAG 且装有 latexdiff）
if [[ -n "${BASE_TAG:-}" ]] && command -v latexdiff >/dev/null 2>&1; then
  echo "[Gate 7] Generating latexdiff PDFs against $BASE_TAG..."
  mkdir -p overnight_artifacts/diff
  git show "${BASE_TAG}:paper/main.tex" > overnight_artifacts/diff/old_main.tex
  git show "${BASE_TAG}:paper/supplement.tex" > overnight_artifacts/diff/old_supplement.tex
  latexdiff overnight_artifacts/diff/old_main.tex paper/main.tex > overnight_artifacts/diff/diff_main.tex || true
  latexdiff overnight_artifacts/diff/old_supplement.tex paper/supplement.tex > overnight_artifacts/diff/diff_supplement.tex || true
  cp paper/references.bib overnight_artifacts/diff/
  (cd overnight_artifacts/diff && latexmk -pdf -interaction=nonstopmode diff_main.tex diff_supplement.tex >/dev/null) || true
  echo "[INFO] Diff PDFs generated in overnight_artifacts/diff/ (if latexdiff succeeded)."
fi

# 8. 检查必备交付文档是否生成
echo "[Gate 8] Checking required deliverables..."
for doc in overnight_artifacts/01_AUDIT_REPORT.md \
           overnight_artifacts/02_VERIFICATION_LOG.md \
           overnight_artifacts/REJECTED_PROPOSALS.md \
           overnight_artifacts/MORNING_REPORT.md; do
  if [[ ! -s "$doc" ]]; then
    echo "[FAIL] Missing or empty required report: $doc"
    FAIL=1
  fi
done

if [[ "$FAIL" -ne 0 ]]; then
  echo "=========================================="
  echo "  GATE FAILED: DO NOT STOP YET! FIX ISSUES."
  echo "=========================================="
  exit 1
fi

echo "=========================================="
echo "  ALL VERIFICATION GATES PASSED!"
echo "=========================================="
