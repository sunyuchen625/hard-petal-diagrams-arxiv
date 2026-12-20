"""Aggregate every joint cell, with independent marginals and hostile inputs."""
from collections import Counter
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit('Assertions required.')
here=Path(__file__).resolve().parent
logs=here.parents[1]/'logs'
scripts=here.parents[3]/'scripts'
checks=run_path(str(scripts/'verify_overnight_frequency.py'))
marked=run_path(str(scripts/'verify_overnight_marked.py'))
fast=run_path(str(here.parent/'exchanges/exchange.py'))
old={int(row.split()[0]):tuple(map(int,row.split())) for row in
     (logs/'census2').read_text().splitlines() if row and row[0].isdigit()}


def parse(text,n):
    cells={}
    for row in text.splitlines():
        size,t,y,ell,short,b,status,weight=map(int,row.split())
        assert n==size and 0<=status<=3 and weight>0
        assert 0<=short<=t<=(n+1)//2
        assert 0<=y and 0<=ell<=y and 0<=y+ell<=b<=n
        assert short<=y+ell<=2*short and t<=b<=2*t
        assert 0<=t-short<=b-y-ell
        assert int(b>0)==int(t>0) and (not status or t>=2)
        assert (not ell or (short>=2 and status and n>=9))
        key=(t,y,ell,short,b,status)
        assert key not in cells
        cells[key]=weight
    return cells


def compare(left,right,n):
    u,v=parse(left,n),parse(right,n)
    assert left==right and u==v
    return u


def report(n,cells,unit,one):
    table=Counter()
    for (t,y,ell,short,b,status),a in cells.items():
        for k,x in enumerate((1,status!=0,status==0,status<2,t==0,y==0,y,ell>0,
                              ell,comb(ell,2),status and not ell,status==2,status==3)):
            table[k]+=a*x
        table['h1']+=a*(t<=1)
        table['missing']+=a*(t!=short)
        table['bad']+=a*b
        table['degree']+=a*t
        table['multiple']+=a*(ell>=2)
    A,AB,R,D,C,noV,sumV,L,sumL,pairs,noL,immediate,delayed=(table[k] for k in range(13))
    assert A==R+AB==D+immediate+delayed==unit
    assert AB==L+noL and sumL==n*one
    assert C<=table['h1']<=R<=D<=A<=factorial(n-1)
    if n<=13:
        assert table['multiple']==old[n][13]
        assert (A,AB,R,D,C,noV,sumL)==checks['expected'][n]
        assert (n,A,AB,R,D,C,noV,sumV,L,sumL,pairs,noL,immediate,delayed)==tuple(
            old[n][i] for i in (*range(11),12,16,17))
    print(n,len(cells),A,AB,R,D,C,noV,sumV,L,sumL,pairs,noL,immediate,delayed,
          table['h1'],table['missing'],Fraction(table['h1'],D))
    return (A,AB,R,D,C,noV,sumV,L,sumL,pairs,noL,immediate,delayed,table['h1'],table['missing'])


def attack(n,left,right):
    rows=left.splitlines(keepends=True)
    swapped=[r for r in rows]
    # The two rows differ only in b among the classification keys. The
    # swap preserves every printed marginal including Pr(h=1 | D).
    first=rows[1].split()
    second=rows[2].split()
    assert first[:5]==second[:5] and first[5]!=second[5] and first[6]==second[6]
    first[-1],second[-1]=second[-1],first[-1]
    assert first[-1]!=second[-1]
    swapped[1:3]=[' '.join(row)+'\n' for row in (first,second)]
    for label,case in (('swap weights while preserving all printed marginals',''.join(swapped)),
                       ('duplicate a cell',left+rows[-1]),
                       ('remove a cell',''.join(rows[1:])),
                       ('change order without changing cells',''.join(rows[::-1]))):
        try:
            compare(case,right,n)
        except AssertionError:
            print('Rejected:',label)
        else:
            raise AssertionError(label)


def long_only():
    # No unit gap and no V event. An isolated edge has short side a=4.
    p=(8,3,1,4,2,5,0,6,9,7,10)
    n=len(p)
    assert not checks['gaps'](p)
    seen=[]
    for h in range(n):
        r=checks['cut'](p,h)
        pairs=list(zip(r[1::2],r[2::2]))
        for x,y in pairs:
            if x>y:
                x,y=y,x
            if all((x<u<y)==(x<v<y) for u,v in pairs):
                assert min(y-x,n-(y-x))>=5
                seen.append((h,x,y))
    assert set(seen)=={(h,0,6) for h in (3,4,5)}|{(h,0,5) for h in (6,7,8)}
    analysis=fast['analyse'](p)
    assert not analysis.deletions and not analysis.moves and len(analysis.cover)==1
    cert={(p[b],*sorted((p[i],p[(i+1)%n]))) for i,c in enumerate(analysis.isolated)
          for b in fast['positions'](c,n)}
    assert cert==set(seen)
    print('No short marks, yet a bad edge. Base and endpoints:',seen)


def main(folder):
    print('N cells A AB R D C noV sumV short sumShort pairsShort noShortX '
          'oneExit delayed h=1 tau>tau0 Pr(h=1|D)')
    w=dict(marked['marked'](15))
    assert len(old)==5
    total=0
    for n in range(5,16,2):
        f=folder/f'spectrum1-{n}.tsv'
        g=folder/f'inverse1-{n}.tsv'
        assert f.read_bytes()==g.read_bytes()
        a,b=f.read_text(),g.read_text()
        cells=compare(a,b,n)
        total+=len(cells)
        report(n,cells,checks['bounded'](n),w[n])
        if n==15:
            attack(n,a,b)
    assert total==3150
    long_only()
    print('[OK] All',total,'positive cells and their reference marginals agree.')


if __name__=='__main__':
    assert len(sys.argv)<=2
    main(Path(sys.argv[1]) if len(sys.argv)>1 else logs/'cover')
