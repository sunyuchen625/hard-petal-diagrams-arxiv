"""Measure the class change and single changes on fresh, isolated jobs.
The test layouts are not submission files. Supply the official class, the
three option PDFs and a results directory. Run at the repository root.
Pass --release-only to measure only the current manuscript without option PDFs.
"""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import pymupdf as pdf

if not __debug__:
    raise SystemExit('Assertions required')
cls, figures, out = (Path(p).resolve() for p in sys.argv[1:4])
out.mkdir(exist_ok=True, parents=True)
base = '39faee44fa77212e5dad9484d391022c863cf753'
sha=lambda b: hashlib.sha256(b).hexdigest()
assert sha(cls.read_bytes())=='e257a57fe0b91434c54fe99304ef8c7fa8abef30b36c08f98d5df74a649b9e46'
def old(filename):
    return subprocess.check_output(['git','show',base+':paper/'+filename])
paper=Path('paper')
article=(paper/'main.tex').read_text()
supp=(paper/'supplement.tex').read_text()
bib=(paper/'references.bib').read_bytes()
def replace(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def switch(s):
    s=replace(s,r'\documentclass[11pt]{amsart}',r'\documentclass{birkjour}')
    return replace(s,r'\subjclass[2000]',r"""\renewcommand{\subjclassname}{Mathematics Subject Classification (2000)}
\subjclass""")

captions={
'A':r"""The one-insertion obstruction and two optimal first peaks.
The set \(U\) is the dihedral closure of \(\Tp(S)\). At moves zero
and one the two paths have the same relative sizes but different words.
The solid and dashed paths use \(k\ge2\) and \(k\ge1\), respectively.""",
'B':r"""Common-edge avoidance and rigidity (left) and their
difference (right). The left ordinate is linear and truncated.
The other scales are logarithmic. Counts through thirteen are
from Section~S4. Beyond that size the left curve uses exact
inclusion and exclusion. The loss is zero at five and seven.
The dotted line on the right gives only the leading term.""",
'C':r"""Two uses of matchings. Above, seven-petal endpoints from \(f\)
after exactly \(i\) insertions in Section~S1. The layers may overlap.
Below, an independent example on \(\Omega_{13}\). Both \(E_5\) and
\(E_7\) straddle \(\{5,6\}\), ruling out an exchange on \(E_3,E_9\)."""
}
intro=r'\section{The obstruction after one insertion}'
at={'A':intro, 'B':'The circular dinner-table expansion', 'C':r'\subsection{Replacing a surviving strand}'}

table=r"""\begin{table}[htbp]
\centering
\caption{Minimum peaks for the two targets. The second column
concerns a first decrease, the third a minimal diagram.}
\small
\begin{tabular}{lll}
\toprule
Word of length \(N\)& First decrease & Minimum\\
\midrule
\(L_{4k+1}\), \(k\ge2\) & \(N+4\) & \(N+4\) if \(k=2,3\)\\
\(L_{4k+3}\), \(k\ge1\) & \(N+2\) & \(N+2\) if \(k=1,2,3\)\\
\(\Omega_N\), \(N\ge9\) & \(N+2\) & \(N+2\)\\
Theorem~\ref{thm:all-knots} & \(N+2\) & \(N+2\)\\
Theorem~\ref{thm:four}, minimal target & \(N+4\) & \(N+4\)\\
\bottomrule
\end{tabular}
\end{table}
"""
odd=r"""\begin{lemma}
Let \(N=qs+r\) be odd with \(2\le s<N/2\), \(\gcd(s,N)=1\)
and \(1\le r<s\). For the step \(s\), the number of odd runs at
each edge is \(2s-r\) for even \(q\) and \(s+r-2\) for odd \(q\).
\end{lemma}
\begin{proof}
Translate the edge to \(0,s\). The short side consists of the entries
at \(j_i=\lceil iN/s\rceil\), \(1\le i<s\), each a singleton run.
With \(j_0=1,j_s=N\), the gaps are \(q\) or \(q+1\) and sum to
\(N-1\), so exactly \(r-1\) have length \(q+1\). Each contributes
a run one shorter than the gap on the opposite side.
\end{proof}
"""
def variant(name):
    s=article
    if name=='summary':
        return replace(s,intro,table+'\n'+intro)
    if name=='runs':
        a=r'\section{From the unknot to an arbitrary knot}'
        return replace(s,a,odd+'\n'+a)
    if name=='disclosure':
        # Hypothetical only. Never change a declaration in any source file.
        for i in ['orders','returns']:
            a=r'}'+'\n'+r'\label{fig:'+i+'}'
            b=r' Codex assisted with the TikZ layout and the checks of the plotted data.'
            s=replace(s,a,b+a)
        return s
    if name=='without-strides':
        return s[:s.index(r'\subsection{Larger steps}')]+s[s.index(r'\section{From the unknot'):]
    if name=='omit-refinement':
        a=s.index('Given these slots the even interval')
        b=s.index(r'\emph{Exchanges and first decreases.}',a)
        return s[:a]+r"""The matching argument improves \(F_N\) by a factor \(3/8\)
using a fourth-order Bonferroni estimate on an even interval.

"""+s[b:]
    if name=='full-exchange':
        a=s.index('The sum is at most')
        b=s.index(r'\emph{Exchanges and first decreases.}',a)
        return s[:a]+supp[supp.index('The sum is empty for'):supp.index(r'\subsection*{Exchanges that lead')]+s[b:]
    if name=='release':
        return s
    for f in name:
        width=r'[width=.91\linewidth]' if f=='B' else ''
        block=(r'\begin{figure}[htbp]'+'\n'+r'\centering\includegraphics'+width+'{'+f+'.pdf}\n'+
               r'\caption{'+captions[f]+'}\n'+r'\label{fig:option'+f+'}\n'+r'\end{figure}'+'\n\n')
        s=replace(s,at[f],block+at[f])
    return s

headers=['variant','class','pages','page_delta','last_text_y_bp','over','under','warnings',
         'option_pages','source_sha256','pdf_sha256']
results=[]
def build(name,mode,tex,bibliography):
    if mode=='birkjour':
        tex=switch(tex)
    with tempfile.TemporaryDirectory() as d:
        td=Path(d)
        shutil.copyfile(cls,td/'birkjour.cls')
        for letter in ('' if '--release-only' in sys.argv else 'ABC'):
            shutil.copyfile(figures/(letter+'.pdf'),td/(letter+'.pdf'))
        (td/'main.tex').write_text(tex)
        (td/'references.bib').write_bytes(bibliography)
        job=subprocess.run(['latexmk','-pdf','-halt-on-error','-interaction=nonstopmode','main.tex'],
                           cwd=td,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if job.returncode:
            print(job.stdout[-1500:])
            job.check_returncode()
        log=(td/'main.log').read_text(errors='replace')
        aux=(td/'main.aux').read_text()
        pages=','.join(a+b for a,b in re.findall(r'\\newlabel\{fig:option([ABC])\}\{\{[^}]+\}\{(\d+)\}',aux))
        over=log.count('Overfull')
        under=log.count('Underfull')
        warnings=len(re.findall(r'Warning|warning[: (]',log))
        detail=[x for x in log.splitlines() if re.search('Overfull|Underfull|Warning|warning[: (]|Missing character',x)]
        assert not any(x in log for x in ['undefined references','undefined citations','Missing character'])
        f=td/'main.pdf'
        doc=pdf.open(f)
        text=''.join(p.get_text() for p in doc)
        assert '??' not in text
        y=max(t[3] for t in doc[-1].get_text('words'))
        if name=='release':
            assert len(doc)<=20 and over+under+warnings==0
        if name=='baseline':
            assert len(doc)==19
        if mode=='birkjour' and name in ('release','baseline'):
            for ext in ['log','pdf','aux']:
                shutil.copyfile(td/('main.'+ext),out/(name+'.'+ext))
        row=[name,mode,len(doc),len(doc)-20,f'{y:.2f}',over,under,warnings,pages,sha(tex.encode()),sha(f.read_bytes())]
        results.append(row)
        print(*row[:9],*detail[:4],flush=True)

print('birkjour.cls',sha(cls.read_bytes()),'base',base)
for mode in ('amsart','birkjour'):
    if '--release-only' in sys.argv:
        build('release',mode,article,bib)
        continue
    build('baseline',mode,old('main.tex').decode(),old('references.bib'))
    names=['release','A','B','C','summary','runs','disclosure','ABC','without-strides','omit-refinement','full-exchange']
    for variant_name in names:
        build(variant_name,mode,variant(variant_name),bib)
(out/'budget.tsv').write_text('\n'.join('\t'.join(map(str,row)) for row in [headers]+results)+'\n')
print('[OK] Measured',len(results),'isolated layouts. Deltas relative to the 20-page working budget.')
