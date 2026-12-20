#!/usr/bin/env bash
# Run after building HardPetal with the pinned toolchain.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
test -s lean/.lake/build/lib/lean/HardPetal/FigureEightLayers.olean
test -s scripts/verify_small_n.py
prefix=$(cd lean && lean --print-prefix)
export PATH="$prefix/bin:$PATH" LEAN_PATH="$PWD/lean/.lake/build/lib/lean"
work=$(mktemp -d "${TMPDIR:?Set an isolated scratch directory}/members.XXXXXXXX")
echo "$work"
lean --version
python3 -I -c 'import sys; assert __debug__ and sys.version_info >= (3,10); print(sys.version)'
sha256sum "$src"/{run.sh,LayerDump.lean,read_python.py,orbit.cpp,compare.py} \
  scripts/{verify_all,verify_small_n}.py lean/HardPetal/FigureEightLayers.lean \
  lean/.lake/build/lib/lean/HardPetal/FigureEightLayers.olean | tee "$work/sources.sha256"
time g++ -std=c++17 -O2 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS "$src/orbit.cpp" -o "$work/orbit"
time "$work/orbit" "$work/cpp.records"
time python3 -I "$src/read_python.py" "$work/python.records"
time lean -j1 --run "$src/LayerDump.lean" "$work/lean.records"
time python3 -I "$src/compare.py" "$work"
sha256sum --quiet --strict -c "$work/sources.sha256"
