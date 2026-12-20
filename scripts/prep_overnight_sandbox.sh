#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:/Library/TeX/texbin:$PATH"

# 用法: MATHLIB4_DIR=/path/to/mathlib4 bash scripts/prep_overnight_sandbox.sh
REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

if [[ -n "$(git status --porcelain)" ]]; then
  echo "[ERROR] 当前工作区有未提交修改，请先 commit 或 stash，确保可以无损回滚！"
  git status --short
  exit 1
fi

STAMP="$(date +%Y%m%d-%H%M)"
BASE_TAG="baseline-pre-astra-${STAMP}"
WORK_BRANCH="astra-overnight-${STAMP}"

git tag -a "$BASE_TAG" -m "Immutable baseline before GPT-6.3 Astra overnight run ($STAMP)"
git checkout -b "$WORK_BRANCH"

mkdir -p overnight_artifacts prompts

echo "=== Baseline Pre-flight Check ($STAMP) ===" | tee overnight_artifacts/BASELINE_STATUS.log
echo "Base tag: $BASE_TAG" | tee -a overnight_artifacts/BASELINE_STATUS.log
echo "Work branch: $WORK_BRANCH" | tee -a overnight_artifacts/BASELINE_STATUS.log

# 1. Lean 基础工程基线校验
(cd lean && lake build && lake env lean -j1 HardPetal/Main.lean) 2>&1 | tee -a overnight_artifacts/BASELINE_STATUS.log

# 2. Lean 几何证明校验（如提供了 MATHLIB4_DIR）
if [[ -n "${MATHLIB4_DIR:-}" && -d "${MATHLIB4_DIR}" ]]; then
  ./lean/HardPetalProofs/verify.sh "$MATHLIB4_DIR" 2>&1 | tee -a overnight_artifacts/BASELINE_STATUS.log
else
  echo "[WARN] 未设置 MATHLIB4_DIR，跳过 HardPetalProofs 基线校验（建议设置后再跑通宵任务）" | tee -a overnight_artifacts/BASELINE_STATUS.log
fi

# 3. Python 断言校验
python3 -I scripts/verify_all.py 2>&1 | tee -a overnight_artifacts/BASELINE_STATUS.log
python3 -I scripts/verify_small_n.py 2>&1 | tee -a overnight_artifacts/BASELINE_STATUS.log

# 4. LaTeX 基准编译
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex supplement.tex) >> overnight_artifacts/BASELINE_STATUS.log 2>&1

echo ""
echo "[OK] 隔离分支 $WORK_BRANCH 已就绪，基线标签为 $BASE_TAG。"
echo "[NEXT] 请打开 ChatGPT 桌面端 Codex -> 选 GPT-6.3 Astra -> 点亮 ∞ (Persistent) -> 粘贴 prompts/astra_overnight_prompt.md。"
