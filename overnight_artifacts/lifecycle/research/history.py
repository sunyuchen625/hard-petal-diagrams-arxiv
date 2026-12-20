"""Re-evaluate what was removed after 0bee5a7. Run at the repository root.

The row scan uses Temperley--Lieb smoothings on grid vertices. It never
builds Gauss words or enumerates all crossing bit strings. No historical
source is executed here. The original two scripts can be run separately.
"""
from collections import Counter
from itertools import permutations
from math import comb
from pathlib import Path
from random import Random
from runpy import run_path
from subprocess import check_output

if not __debug__:
    raise SystemExit("Assertions are required.")
old='0bee5a702dea0a0cd09e8b4a92367b633edb7239'
sup=check_output(['git','show',old+':paper/supplement.tex'],text=True)
read=run_path(str(Path('scripts/verify_overnight_manuscript.py')))


def classify(p):
    """A, orbit rigidity, direct rigidity and A minus R by cyclic colour runs."""
    n=len(p)
    traversal=tuple(zip(p,p[1:]+p[:1]))
    if any(abs(a-b)==1 for a,b in traversal):
        return 0,0,0,0
    a=int(p[1]!=n-1 and p[-1]!=n-1) # only for words starting at 0
    direct=rigid=True
    edges={(x,y) for i,j in traversal for x,y in ((i,j),(j,i))}
    for u,v in edges:
        d=(v-u)%n
        if d<3 or ((u+1)%n,(v-1)%n) not in edges:
            continue
        # The outer traversal pair u,v is already a complete colour run.
        # Walk the complementary traversal arc. Its boundary cannot merge.
        b=p.index(u)
        if p[(b+1)%n]!=v:
            b=(b-1)%n
        odd=parity=0
        last=-1
        for off in range(2,n):
            z=(p[(b+off)%n]-u)%n
            colour=2 if z in (1,d-1) else int(1<z<d-1)
            if colour!=last:
                odd+=parity
                parity=0
                last=colour
            parity^=1
        if odd+parity==1:
            rigid=False
            if u!=n-1 and v!=0: # neither transposition crosses the height cut
                direct=False
                break
    return a,int(a and rigid),int(direct),int(a and not rigid)


def join(part,i,j,make):
    """Connect the two incoming ports and optionally start a new arc."""
    links={a:b for e in part for a,b in (e,e[::-1])}
    x,y=links[i],links[j]
    out=[e for e in part if i not in e and j not in e]
    if x!=j:
        out.append(tuple(sorted((x,y))))
    if make:
        out.append((i,j))
    return tuple(sorted(out)),int(x==j)


def relabel(part,i,j):
    def swap(a):
        return j if a==i else i if a==j else a
    return tuple(sorted(tuple(sorted(map(swap,e))) for e in part))


def bracket(p):
    """Process a grid from bottom to top, west to east.

    A horizontal cut carries a pairing of its open strands. The current
    horizontal port has index -1. At an over-vertical crossing the A
    smoothing joins W-S and E-N. The other smoothing joins W-N and S-E.
    """
    n=len(p)
    if n==1:
        return ((0,1),),0,0
    def c(j):
        return ((n+1)//2*j)%n
    vertical={c(j):(p[j],p[(j+1)%n]) for j in range(n)}
    horizontal={p[j]:(c(j-1),c(j)) for j in range(n)}
    states=Counter({((),0,0):1})
    writhe=crossings=0
    for y in range(n):
        x0,x1=horizontal[y]
        left,right=sorted((x0,x1))
        for x in range(left,right+1):
            y0,y1=vertical[x]
            bottom,top=sorted((y0,y1))
            if x in (left,right):
                assert y in (bottom,top)
                w,s=x==right,y==top
            elif bottom<y<top:
                w=s=True
            else:
                continue
            cross=left<x<right
            if cross:
                crossings+=1
                writhe+=1 if (x1-x0)*(y1-y0)<0 else -1
            nxt=Counter()
            for (part,a,r),total in states.items():
                assert (any(-1 in e for e in part),any(x in e for e in part))==(w,s)
                if w and s:
                    new,loop=join(part,-1,x,cross)
                    nxt[new,a+int(cross),r+loop]+=total
                if cross or w!=s:
                    nxt[relabel(part,-1,x),a-int(cross),r]+=total
                if not w and not s:
                    nxt[tuple(sorted(part+((-1,x),))),a,r]+=total
            states=nxt
    assert sum(states.values())==2**crossings
    polynomial=Counter()
    for (part,a,r),weight in states.items():
        assert not part and r>=1
        for j in range(r):
            power=3*writhe-(a+2*(r-1)-4*j)
            assert power%4==0
            polynomial[power//4]+=(-1 if (writhe+r-1)%2 else 1)*comb(r-1,j)*weight
    assert sum(polynomial.values())==1
    return tuple(sorted((i,b) for i,b in polynomial.items() if b)),crossings,writhe


def jones():
    previous=set()
    for n in (1,3,5,7,9):
        stats=Counter()
        current=set()
        small=[]
        rigid=set()
        for tail in permutations(range(1,n)):
            p=(0,)+tail
            a,r,d,x=classify(p) if n>=5 else (0,0,0,0)
            if n>=5:
                stats['gapless']+=a
                stats['direct']+=d
                if r:
                    rigid.add(p)
                assert x==a-r
            if n==9 and not r:
                continue
            key=bracket(p)[0]
            current.add(key)
            if r:
                stats['rigid']+=1
                if key not in previous:
                    stats['minimal']+=1
                else:
                    small.append(p)
        if n>=5:
            assert (stats['gapless'],stats['rigid'],stats['minimal'])=={
                5:(2,2,2),7:(46,46,44),9:(3106,2530,2060)}[n]
        if n==7:
            assert stats['direct']==58 and set(small)=={
                tuple(2*j%7 for j in range(7)),tuple(-2*j%7 for j in range(7))}
        if n==9:
            assert stats['direct']==3208 and len(small)==470
            blocks=0
            while rigid:
                orb=read['orbit'](next(iter(rigid)))
                assert orb<=rigid and len({bracket(v)[0] for v in orb})==1
                rigid-=orb
                blocks+=1
            assert blocks==186
        if n<=7:
            previous|=current
            if n>=5:
                assert len(previous)=={5:3,7:10}[n]
        print(n,dict(stats),'rigid with shorter Jones match',len(small),flush=True)
    w=(0,5,3,1,4,6,2)
    q=read['Q']
    assert str(w).replace(' ','') in sup
    assert read['cut'](tuple((6-x+6)%7 for x in w))==q
    assert bracket(w)==(((-2,1),(-1,-1),(0,1),(1,-1),(2,1)),4,0)
    assert bracket(q)==(bracket(w)[0],9,1)
    assert bracket(read['linear'](5))[0]==((1,1),(3,1),(4,-1))
    print('W4 vs q',bracket(w),bracket(q),'checked.',flush=True)


def perturbed():
    for k in range(2,41):
        p=(*range(0,4*k-3,2),1,4*k-3,4*k-1,*range(3,4*k-4,2),4*k,4*k-2)
        assert classify(p)==(1,1,1,0)
        peak=len(p)
        for s in (f'I+{4*k-1},{4*k-3}',f'X{4*k},{4*k-2},{4*k+1}',f'D{4*k}',
                  f'X{4*k},0,{4*k-2}',f'D{4*k-3}','D1',f'D{4*k-5}','D0'):
            p=read['move'](p,s)
            peak=max(peak,len(p))
        assert p==read['linear'](4*k-7) and peak==4*k+3
    print('Perturbations k=2,...,40. Eight legal steps to L(4k-7).',flush=True)


def random_table():
    rng=Random(20261126)
    for n in (7,9,11,15,21,31,51,101):
        counts=[0]*4
        for _ in range(50000):
            a=list(range(1,n))
            rng.shuffle(a)
            for i,x in enumerate(classify((0,*a))):
                counts[i]+=x
        row=str(n)+''.join('&'+format(x/50000,'.5f')[1:] for x in counts)
        assert ('\n'+row+r'\\') in sup.replace(' ',''), row
        print(n,'raw counts',counts,'row',row,flush=True)


if __name__=='__main__':
    jones()
    perturbed()
    random_table()
    print('[OK] Historical grid scan, reductions and all eight seeded sample rows.')
