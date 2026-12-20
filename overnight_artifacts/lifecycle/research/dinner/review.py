"""Cross-check the separate note from the repository root.

Requires SymPy, Poppler and the complete research tree, including marked_series.
Run with python3 -I. Run the two mathematical checks before reading the table.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import re
from runpy import run_path
from subprocess import check_output

if not __debug__:
    raise SystemExit('Assertions required.')

here = Path(__file__).resolve().parent
src = here / 'finite-note.tex'
pdf = src.with_suffix('.pdf')


def rows():
    # f(2), f(3), ... from ratios and conditional probabilities.
    # Use inclusion on subsets of the three stretches for B_*.
    shapes = run_path(str(here / 'exact.py'))['paths']
    result = []
    for n in range(9, 19, 2):
        m = (n - 5) // 2
        r = 2*m
        b = F(1, 3) if r < 8 else max(shapes(r))
        d = '---' if r < 8 else str((12-r)//2)
        weight = F(n, n-2)*F(n, n-4)
        short = F(m, m+2)*F(m, m+1)
        s = F(0)
        f = F(1)
        for t in range(1, m//2+1):
            f *= F(2*t-1, r-2*t+1)
            assert f == F(comb(m,t), comb(r,2*t))
            if t >= 2:
                s += (m+1 if t*2 == m else r+2)*f
        margin = F(1,3)-weight*(short*b+F(9,64)*s)
        assert margin > 0
        result.append([str(n),d,str(b),str(s),str(margin)])
    return result


def check(tex, page, expected):
    assert tex.count(r'\midrule') == tex.count(r'\bottomrule') == 1
    table = tex.split(r'\midrule')[1].split(r'\bottomrule')[0].strip()
    assert table.endswith(r'\\')
    literal = [[c.strip().strip('$') for c in row.split('&')]
               for row in table[:-2].split(r'\\')]
    assert literal == expected, literal
    assert page.count('lower bound on d') == 1
    body = page.split('lower bound on d')[1].split('\n',1)[1].split('Thus N')[0]
    lines = [s.strip().replace('—','---').split() for s in body.splitlines() if s.strip()]
    # Check the whole page for an unexpected table row outside the block.
    assert [s.strip().replace('—','---').split() for s in page.splitlines()
            if re.match(r'^\s*\d+\s+\S+\s+\d+/\d+\s+',s)] == lines
    assert lines == expected, lines


def review():
    for file in (here/'algebra.py',here/'exact.py',src,pdf,Path(__file__),
                 here.parent/'marked_series.py',Path('scripts/verify_overnight_frequency.py'),
                 Path('scripts/verify_overnight_manuscript.py'), Path('scripts/verify_overnight_chords.py'),
                 Path('scripts/verify_overnight_petaluma.py'), Path('scripts/verify_overnight_marked.py')):
        print(sha256(file.read_bytes()).hexdigest(),file.resolve().relative_to(Path.cwd()))
    for test in ('algebra.py','exact.py'):
        run_path(str(here/test),run_name='__main__')
    assert re.search(r'(?m)^Pages:\s*5$',check_output(['pdfinfo',pdf],text=True))
    fonts = check_output(['pdffonts',pdf],text=True).splitlines()[2:]
    assert fonts and all(line.split()[-5:-2]==['yes']*3 for line in fonts)
    pages = check_output(['pdftotext','-layout',pdf,'-'],text=True).strip().split('\f')
    assert len(pages)==5 and all('??' not in p for p in pages)
    a,b = src.read_text(),pages[-1]
    expected=rows()
    check(a,b,expected)
    lines = b.splitlines()
    i,j = [i for i,line in enumerate(lines) if line.strip().endswith(('19/420','1499/181440'))]
    assert j == i+1
    lines[i],lines[j] = lines[j],lines[i]
    for label,t,p in (
        ('margin in source',a.replace('279/112112','278/112112'),b),
        ('central weight in extract',a,b.replace('3/7','6/7')),
        ('shape bound in source',a.replace('41/168','40/168'),b),
        ('order in extract',a,'\n'.join(lines)),
        ('extra row in extract',a,b+'\n19 0 1/3 0 1/3\n'),
        ('missing cell in extract',a,b.replace('55/252',''))):
        try:
            check(t,p,expected)
        except AssertionError:
            print('[REJECTED]',label)
        else:
            raise AssertionError(label)
    print('[OK] Five source and PDF rows,',len(fonts),'embedded fonts with ToUnicode.')


if __name__=='__main__':
    review()
