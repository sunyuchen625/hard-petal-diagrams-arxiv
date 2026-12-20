"""Recover unsigned slot rows by union size, including all small odd sizes.

Unlike the series calculation, handle covers of the entire height circle in
a separate finite loop. Here 'cover' refers to covering every unit interval
by a height support, not to a vertex cover of the graph of reading edges.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product, chain
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit('Assertions required.')
T=run_path(str(Path(__file__).with_name('transfer.py')))


def cost(arcs,n=None):
    # Preserve the two signs before cancellation. Units may never be kept.
    edges=[(x,x+d if n is None else (x+d)%n) for x,d in arcs if d>1]
    k=len(arcs)
    v=Counter()
    for h in range(len(edges)+1):
        for chosen in combinations(edges,h):
            score=min(len(set(t)) for t in product(*chosen))
            v[score,(k-h)%2]+=1
    return v


def record(rows,n,k,r,L,s,arcs,ways,circular=False):
    if L==0 and n<=31:
        raw=ways*F(n,k)
        assert raw.denominator==1
        rows[n,r,k-r,s]+=raw.numerator
    if n>=9 and ways:
        for (d,sign),total in cost(arcs,n if circular else None).items():
            rows[n,k,r,L,s,d,sign]+=total*ways


def shapes(rows):
    count=0
    for k in range(1,5):
        for blocks in T['configurations'](k):
            h=len(blocks)
            s,chosen=T['pack'](blocks)
            arcs=tuple((a,b-a) for a,b in chosen)
            r=sum(d==1 for a,d in arcs)
            L=sum(d==4 for a,d in arcs)
            required=tuple(sorted(set(chosen)|{(a+1,b-1) for a,b in chosen if b-a==4}))
            g=s-len(required)
            ways=T['gaps'](s,required)
            div=prod(factorial(i) for i in Counter(blocks).values())
            for n in range(9 if L else 5,44,2):
                if n<s:
                    continue
                # Count placements of shapes on the height circle,
                # then orient and order paths in the reading circle.
                npos=F(n*prod(n-s+j for j in range(1,h)),div)
                assert npos.denominator==1
                fills=sum(val*comb((n-s-o)//2+g-1,g-1) for o,val in ways.items() if n-s>=o)
                record(rows,n,k,r,L,s,arcs,npos*fills*F(k,n))
            count+=1
    print(count,'multisets of interval components checked before cancellation.')


def rotations(arcs,n):
    return {tuple(sorted(((x+t)%n,d) for x,d in arcs)) for t in range(n)}


def cyclic_placements(arcs,n):
    # Every height is specified. Build the forced paths and directly scan
    # cyclic permutations of these paths. Crossing the height cut is allowed.
    wires=set()
    must=set()
    for x,d in arcs:
        y=(x+d)%n
        wires.add(tuple(sorted((x,y))))
        if d>1:
            h=(x+d//2)%n
            must.add((x,h,y))
        if d==4:
            t=(x+1)%n
            u=(x+3)%n
            wires.add(tuple(sorted((t,u))))
            must.add((t,h,u))
    blocks=T['forest'](n,wires)
    if not blocks:
        return 0
    total=0
    dirs=[(p,p[::-1]) if len(p)>1 else (p,) for p in blocks]
    for paths in product(*dirs):
        for perm in permutations(paths[1:]):
            order=tuple(chain(paths[0],*perm))
            pos=[0]*n
            for i,x in enumerate(order):
                pos[x]=i
            if all(abs((pos[x]-pos[h])%n-(pos[y]-pos[h])%n)==1 and
                   min((pos[x]-pos[h])%n,(pos[y]-pos[h])%n)%2==1 for x,h,y in must):
                total+=1
    return total


def wrapping(rows):
    count=0
    for n in (5,7,9,11):
        lengths=(1,2) if n<9 else (1,2,4)
        universe=tuple(product(range(n),lengths))
        for k in range(1,5):
            for arcs in combinations(universe,k):
                if sum(d for x,d in arcs)<n:
                    continue
                r=sum(d==1 for x,d in arcs)
                L=sum(d==4 for x,d in arcs)
                if L>2:
                    continue
                if len({(x+i)%n for x,d in arcs for i in range(d)})!=n:
                    continue
                orbit=rotations(arcs,n)
                if arcs!=min(orbit):
                    continue
                ways=cyclic_placements(arcs,n)
                record(rows,n,k,r,L,n,arcs,F(k*len(orbit)*ways,n),True)
                count+=1
    print(count,'additional orbits covering the entire circle checked.')


def parse(path):
    result={}
    for t in Path(path).read_text().splitlines():
        *key,v=map(int,t.split())
        key=tuple(key)
        assert key not in result
        result[key]=v
    return result


def compare(data,expected):
    errors={k:(data.get(k),expected.get(k)) for k in data.keys()|expected.keys()
            if data.get(k)!=expected.get(k)}
    assert not errors,(len(errors),sorted(errors.items())[:10])


def audit(plain,family):
    rows=Counter()
    shapes(rows)
    wrapping(rows)
    assert all(F(v).denominator==1 for v in rows.values())
    for length,data in ((4,parse(plain)),(7,parse(family))):
        expected={k:int(v) for k,v in rows.items() if len(k)==length}
        compare(data,expected)
        for label in (['added zero','missing positive']+(['missing zero'] if length==4 else [])):
            changed=data.copy()
            if label=='added zero':
                changed[(0,)*length]=0
            elif label=='missing positive':
                del changed[next(k for k in data if data[k]>0)]
            else:
                del changed[next(k for k in data if not data[k])]
            try:
                compare(changed,expected)
            except AssertionError as err:
                assert err.args[0][0]==1
                print('Rejected',label,'for',length,'indices.')
            else:
                raise AssertionError(label)
        print('Exact agreement for all',len(data),'keys with',length,'indices.')
        if length==7:
            for n in range(9,44,2):
                assert data[n,1,0,1,5,1,0]==(n-1)*(n-3)
                assert data[n,1,0,1,5,0,1]==(n-1)*(n-3)
            assert data[17,2,0,1,5,1,0]==56 and data[17,2,0,1,5,1,1]==1008
            for label,keys in (
                ('balanced change at eleven',[(11,1,0,1,5,0,1),(11,1,0,1,5,1,0)]),
                ('opposite signs at seventeen',[(17,2,0,1,5,1,0),(17,2,0,1,5,1,1)]),
            ):
                changed=data.copy()
                for key in keys:
                    changed[key]+=2
                try:
                    compare(changed,expected)
                except AssertionError as err:
                    count,changes=err.args[0]
                    assert count==2 and {k for k,_ in changes}==set(keys)
                    print('Rejected both changed inputs for',label)
                else:
                    raise AssertionError(label)
    print('[OK] All ordinary and marked slot rows by union size and sign.')


if __name__=='__main__':
    audit(sys.argv[1],sys.argv[2])
