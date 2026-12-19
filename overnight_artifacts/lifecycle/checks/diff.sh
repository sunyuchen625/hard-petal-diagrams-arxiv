#!/bin/bash
set -euo pipefail
out=overnight_artifacts/diff
test "$(git rev-parse "${BASE_TAG:?}^{commit}")" = 39faee44fa77212e5dad9484d391022c863cf753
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
# The default deletion of the old fifth heading executes \section, then
# rewinds only the section counter. This resets the subsection and lemma
# counters in Section 4 and makes three duplicate link destinations.
if p.name=='diff_main.tex':
    old=r"""\DIFdelbegin \section{\DIFdel{Rigidity of a random word}}%DIFAUXCMD
\addtocounter{section}{-1}%DIFAUXCMD"""
    assert s.count(old)==1
    s=s.replace(old,r'\DIFdelbegin \par\medskip\noindent\textbf{\DIFdel{Rigidity of a random word}}\par')
    s=s.replace(r'\usepackage{microtype}',r'\usepackage[expansion=false]{microtype}')
s=s.replace(r'\RequirePackage{color}\definecolor{RED}{rgb}{1,0,0}\definecolor{BLUE}{rgb}{0,0,1}',r'\RequirePackage{color}\definecolor{oldtext}{rgb}{0.64,0.12,0.12}\definecolor{newtext}{rgb}{0.02,0.23,0.67}')
s=s.replace(r'\protect\color{blue} \sf #1',r'\protect\color{newtext}#1')
s=s.replace(r'\protect\color{red} \scriptsize #1',r'\protect\color{oldtext}#1')
s=s.replace(r'\begin{document}',r"""
% Room for deleted displays whose local spacing commands were commented out.
\addtolength{\textwidth}{18pt}
\calclayout
\setlength{\emergencystretch}{1.5em}
\begin{document}
\raggedbottom""")
s=s.replace(r'\bibliographystyle{amsplain}',r'\raggedright\bibliographystyle{amsplain}')
s=s.replace(r'\maketitle',r"""\maketitle
\begin{center}\small
Changes from \texttt{39faee4}\enspace
{\color{oldtext}Deleted text}\quad {\color{newtext}Added text}
\end{center}""",1)
assert s.count(r'\DIFadd{')>15 and s.count(r'\DIFdel{')>3
s=re.sub(r'(?m)^(%DIF (?:DEL|ADD) [^ ]+)\s+[^\n]+$',r'\1',s)
# CFONT can fuse neighboring replacements, in particular the old and new figure numbers.
s=re.sub(r'(\d\}\\DIFdelend) (?=\\DIFaddbegin \\DIFadd\{\d\})',r'\1\\,\\(\\rightarrow\\)\\,',s)
s=re.sub(r'(?<=\S)(\}\\DIFdelend) (?=\\DIFaddbegin \\DIFadd\{)',r'\1\\space ',s)
# Source words on opposite sides of a markup boundary may lose their space.
s=re.sub(r'(?<=[\w)}])(?=\\DIFdelbegin(?:FL)?\s+\\DIFdel(?:FL)?\{[a-zA-Z])',' ',s)
old_caption = r'\DIFdelbeginFL %DIFDELCMD < \caption{%'
s=s.replace(old_caption,r'\par\smallskip'+'\n'+old_caption)
p.write_text('\n'.join(row.rstrip() for row in s.splitlines())+'\n')
PY
done
cd "$out"
latexmk -g -pdf -halt-on-error -interaction=nonstopmode diff_main.tex diff_supplement.tex
for part in main supplement; do
  pdfinfo "diff_$part.pdf" | grep Pages
  if grep -En '^!|Overfull|Underfull|Undefined control sequence|[Ww]arning[: (]|Missing character' "diff_$part.log"; then
    exit 1
  fi
done
