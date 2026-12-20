#!/usr/bin/env bash
# Build the optional author brief outside the checkout.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 TZ=UTC SOURCE_DATE_EPOCH=1797760800
: "${TMPDIR:?Set TMPDIR to a private directory.}"
if [[ $# != 1 ]]; then
    echo "Usage: bash build.sh path/to/new-output-directory" >&2
    exit 2
fi
src=$(cd -- "$(dirname -- "$0")" && pwd -P)
mkdir -- "$1"
cd -- "$1"
cp "$src/morning.tex" .
for pass in 1 2; do
    xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error \
        morning.tex >"pass$pass" || { tail -25 "pass$pass"; exit 1; }
done
mv morning.pdf MORNING_REPORT.pdf
python3 -I -u "$src/qa.py" MORNING_REPORT.pdf --attach
pdftoppm -singlefile -png -r 180 MORNING_REPORT.pdf morning
sha256sum MORNING_REPORT.pdf morning.png
