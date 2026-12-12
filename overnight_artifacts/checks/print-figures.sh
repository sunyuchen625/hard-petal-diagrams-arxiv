#!/bin/bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
python3 -I scripts/verify_overnight_figures.py
out=overnight_artifacts/visual_checks
tmp=$(mktemp -d overnight_artifacts/print.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
python3 -I - "$tmp" <<'PY'
from pathlib import Path
import re
import sys
source = Path('paper/main.tex').read_text()
pictures = re.findall(r'\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}', source, re.S)
assert len(pictures) == 2
preamble = source.split(r'\newtheorem')[0]
(Path(sys.argv[1])/'pictures.tex').write_text(preamble + r"""
\usepackage[active,tightpage]{preview}
\PreviewEnvironment{tikzpicture}
\setlength\PreviewBorder{3pt}
\begin{document}
""" + '\n'.join(pictures) + '\n' + r'\end{document}' + '\n')
PY
(cd "$tmp" && pdflatex -halt-on-error -interaction=nonstopmode pictures.tex >/dev/null)
pdfinfo "$tmp/pictures.pdf" | grep -E '^Pages: +2$'
for i in 1 2; do
  pdftoppm -f "$i" -l "$i" -singlefile -r 600 -gray -tiff -tiffcompression none "$tmp/pictures.pdf" "$tmp/Fig$i"
  pdftoppm -f "$i" -l "$i" -singlefile -r 600 -gray -png "$tmp/pictures.pdf" "$out/Fig$i"
  magick identify -format '%f %wx%h %xx%y %U %r %C\n' "$tmp/Fig$i.tif"
  magick identify -format '%x %y %U %r %C' "$tmp/Fig$i.tif" | grep -Eiq '^600 600 PixelsPerInch .*Gray.* None$'
  magick compare -metric AE "$tmp/Fig$i.tif" "$out/Fig$i.png" null: 2>&1
  echo ' pixel differences'
  cp "$tmp/Fig$i.tif" submission/
done
