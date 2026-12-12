#!/bin/bash
set -euo pipefail
out=overnight_artifacts/diff
mkdir -p "$out"
cp paper/references.bib "$out/"
for part in main supplement; do
  git show "${BASE_TAG:?}:paper/$part.tex" > "$out/old_$part.tex"
  latexdiff --replace-context2cmd=title,date,institute --type=CFONT --math-markup=whole \
    "$out/old_$part.tex" "paper/$part.tex" > "$out/diff_$part.tex"
  python3 -I - "$out/diff_$part.tex" <<'PY'
from pathlib import Path
import re
import sys
p=Path(sys.argv[1])
s=p.read_text()
s=s.replace(r'\RequirePackage{color}\definecolor{RED}{rgb}{1,0,0}\definecolor{BLUE}{rgb}{0,0,1}',r'\RequirePackage{color}\definecolor{oldtext}{rgb}{0.64,0.12,0.12}\definecolor{newtext}{rgb}{0.02,0.23,0.67}')
s=s.replace(r'\protect\color{blue} \sf #1',r'\protect\color{newtext}#1')
s=s.replace(r'\protect\color{red} \scriptsize #1',r'\protect\color{oldtext}#1')
s=s.replace(r'\begin{document}',r'\setlength{\emergencystretch}{1.5em}'+'\n'+r'\begin{document}'+'\n'+r'\raggedbottom')
# CFONT can fuse neighboring replacements, in particular the old and new figure numbers.
s=re.sub(r'(\d\}\\DIFdelend) (?=\\DIFaddbegin \\DIFadd\{\d\})',r'\1\\,\\(\\rightarrow\\)\\,',s)
s=re.sub(r'(?<=\S)(\}\\DIFdelend) (?=\\DIFaddbegin \\DIFadd\{)',r'\1\\space ',s)
# Source words on opposite sides of a markup boundary may lose their space.
s=re.sub(r'(?<=[\w)}])(?=\\DIFdelbegin(?:FL)?\s+\\DIFdel(?:FL)?\{[a-zA-Z])',' ',s)
if p.stem == 'diff_main':
    old=p.with_name('old_main.tex').read_text()
    for pair in ('connected subsurface', 'computations and'):
        assert pair in old
        s=s.replace(pair.replace(' ',''),pair)
old_caption = r'\DIFdelbeginFL %DIFDELCMD < \caption{%'
s=s.replace(old_caption,r'\par\smallskip'+'\n'+old_caption)
p.write_text('\n'.join(row.rstrip() for row in s.splitlines())+'\n')
PY
done
cd "$out"
latexmk -pdf -halt-on-error -interaction=nonstopmode diff_main.tex diff_supplement.tex
for part in main supplement; do
  pdfinfo "diff_$part.pdf" | grep Pages
  if grep -En '^!|Overfull|Undefined control sequence|[Ww]arning:|Missing character' "diff_$part.log"; then
    exit 1
  fi
done
