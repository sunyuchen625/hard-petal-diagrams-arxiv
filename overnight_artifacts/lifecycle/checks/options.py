"""Build three review figures from the exact counts, move rules and TikZ sources.
Use the project root as working directory. No random samples or network access.
"""
from fractions import Fraction
from math import exp, factorial, log, log10
from pathlib import Path
from runpy import run_path
from subprocess import run, check_output
from tempfile import TemporaryDirectory
from PIL import Image, ImageChops
import pymupdf as pdf
import shutil
import sys

if not __debug__:
    raise SystemExit("Assertions required")
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
data=run_path('scripts/verify_overnight_frequency.py')
reader=run_path('scripts/verify_overnight_manuscript.py')
census=run_path('scripts/verify_overnight_census.py')
for source in ('paper/supplement.tex','paper/zh/supplement.tex'):
    census['printed'](Path(source))
for k in range(1,41):
    for n,ops,expected in (
        (4*k+3, f'I-({2*k+2},0) X(0,1,{4*k+3}) D{4*k+2} D{4*k+1}', [0,2,2,0,-2]),
        (4*k+1, f'I-(0,2) I+({2*k+2},1) X(2,0,3) X(6,4,{4*k+3}) D{4*k+2} D{4*k+1} D3',
            [0,2,4,4,4,2,0,-2])):
        if n<7:
            continue
        p=reader['linear'](n)
        levels=[0]
        for step in ops.split():
            p=reader['move'](p,step)
            levels.append(len(p)-n)
        assert levels==expected

w=reader['omega'](13)
assert w[3:11]==(7,4,6,10,2,5,3,8)
reader['check_block'](w,(3,9),5,4,0,(3,7))
counts=[[0,9,0,0],[0,9,1584,0],[0,9,1628,240786],[7,171,2002,252902],[14,1503,45375,388492]]
reader['nonincreasing'](Path('paper/supplement.tex').read_text(),counts)
assert [x[0] for x in counts]==[0,0,0,7,14]
print('Paths, layers and blocked pair checked',w)
style=r"""\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}
\usepackage{amsmath,amssymb,tikz}
\usepackage[active,tightpage]{preview}
\PreviewEnvironment{tikzpicture}
\setlength\PreviewBorder{4pt}
\begin{document}
\input{@@.tex}
\end{document}
"""
def xa(n): return 5+128*log(n/5)/log(101/5)
def xb(n): return 5+116*log(n/9)/log(101/9)
def ya(x): return 1000*float(x)-50
def yb(x): return 34*(log10(float(x))+3)
def path(points,code):
    return r'\draw['+code+'] '+'--'.join(f'({x:.4f},{y:.4f})' for x,y in points)+';\n'
all_rows=['N,A,R,A_intersect_B,F,three_eighths_F,leading_term']
av,rigid,loss,f,part,lead=[],[],[],[],[],[]
for n in range(5,102,2):
    a=data['bounded'](n)
    denom=factorial(n-1)
    au=Fraction(a,denom)
    av.append((xa(n),ya(au)))
    row=[n,au,'','','','','']
    if n in data['expected']:
        a0,b,r,*_=data['expected'][n]
        assert a==a0==b+r
        row[2:4]=[Fraction(r,denom),Fraction(b,denom)]
        rigid.append((xa(n),ya(row[2])))
        if b:
            loss.append((xb(n),yb(row[3])))
    if n>=9:
        F=Fraction(n*(n+2),(n-2)*(n-4)*(n-6))
        lead_value=exp(-2)/n
        row[4:]=[F,3*F/8,lead_value]
        f.append((xb(n),yb(F)))
        part.append((xb(n),yb(3*F/8)))
        lead.append((xb(n),yb(lead_value)))
    all_rows.append(','.join(map(str,row)))
assert len(av)==49 and len(rigid)==5 and len(loss)==3
for pts,width in [(av,133),(rigid,133),(loss,121),(f,121),(part,121),(lead,121)]:
    assert all(0<=x<=width+.001 and 0<y<102 for x,y in pts)
print('A 49 exact, R 5 exact, positive losses 3 exact. F and 3F/8 from N=9.')
(out/'points.csv').write_text('\n'.join(all_rows)+'\n')
(out/'avoid.tikz').write_text(path(av,'afin')+
    ''.join(r'\draw[line width=.8pt,fill=white] '+f'({x:.4f},{y:.4f}) circle (2pt);\n' for x,y in rigid))
(out/'loss.tikz').write_text(path(f,'fupper')+path(part,'afin')+path(lead,'lim')+
    ''.join(r'\fill '+f'({x:.4f},{y:.4f}) circle (1.85pt);\n' for x,y in loss))
(out/'ticks.tikz').write_text(''.join(r'\def\ticks'+key+'{'+
        ','.join(f'{fun(i):.4f}/{i}' for i in ns)+'}\n' for key,fun,ns in [
        ('A',xa,[5,9,21,51,101]),('B',xb,[9,21,51,101])]))
original=Path(__file__).resolve().parents[1]/'visual/options'
for opt in 'ABC':
    if original!=out:
        shutil.copyfile(original/f'{opt}.tex',out/f'{opt}.tex')
    (out/f'build-{opt}.tex').write_text(style.replace('@@',opt))
    with TemporaryDirectory() as t:
        td=Path(t)
        with (td/'compile.log').open('w') as fh:
            r=run(['pdflatex','-halt-on-error','-interaction=nonstopmode','-output-directory='+t,
                'build-'+opt+'.tex'],cwd=out, stdout=fh)
        output=(td/'compile.log').read_text()
        if r.returncode:
            print(output[-1050:])
            r.check_returncode()
        assert 'Overfull' not in output and 'Underfull' not in output and 'Missing character' not in output
        file=out/f'{opt}.pdf'
        shutil.copyfile(td/f'build-{opt}.pdf',file)
        fonts=check_output(['pdffonts',str(file)],text=True)
        assert 'Type 3' not in fonts and all(l.split()[-5]=='yes' for l in fonts.splitlines()[2:])
        doc=pdf.open(file)
        assert len(doc)==1 and doc[0].rect.width < 345 and not doc[0].get_images()
        run(['pdftoppm','-gray','-png','-r','300','-singlefile',str(file),str(out/opt)],check=True)
        run(['pdftoppm','-gray','-r','600','-singlefile',str(file),str(td/'ref')],check=True)
        run(['pdftoppm','-gray','-tiff','-tiffcompression','none','-r','600','-singlefile',
             str(file),str(out/opt)],check=True)
        im=Image.open(out/(opt+'.tif'))
        assert im.tag_v2[259]==1 and im.info['dpi']==(600,600) and im.mode=='L'
        assert not ImageChops.difference(im,Image.open(td/'ref.pgm')).getbbox()
        print(opt,doc[0].rect,im.size,im.mode,im.info['dpi'],'uncompressed, pixel match')
