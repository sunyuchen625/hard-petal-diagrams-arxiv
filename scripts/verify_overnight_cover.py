"""The positive cover in §§4–5. Reproduce the finite joint distributions
independently of the asymptotic proof. No knot classification is used.
"""
from collections import Counter
from itertools import permutations,combinations
from math import comb,factorial
from pathlib import Path
from runpy import run_path
import subprocess as sp
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit('Assertions must be enabled.')
root=Path(__file__).resolve().parents[1]
src=root/'overnight_artifacts/lifecycle/checks'
lib=run_path(str(root/'scripts/verify_overnight_chords.py'))
ref=run_path(str(root/'scripts/verify_overnight_frequency.py'))['expected']
anchors={5:(2,2),7:(128,30),9:(4456,1936),11:(439258,193430),13:(61369760,27994834)}


def direct(n):
    # No quotient beyond the initial zero. Count each bad edge only once.
    table=Counter()
    vertices=list(range(n))
    for tail in permutations(vertices[1:]):
        p=(0,)+tail
        hits=list(lib['isolate'](p))
        bad={(a,b) for a,b,_ in hits}
        units={(a,b) for a,b in bad if b-a in (1,n-1)}
        midpoints={(a,b) for a,b,m in hits if ((a-m)%n,(b-m)%n) in ((1,n-1),(n-1,1))}
        assert units.isdisjoint(midpoints)
        assert {e for e in bad if e[1]-e[0] in (2,n-2)}==midpoints
        for a,b in bad-units-midpoints:
            if b-a>n//2:
                a,b=b,a
            if (b-a)%n in (3,4):
                inside={(a+i)%n for i in range(1,(b-a)%n)}
                assert any({x,y}<=inside for x,y in zip(p,p[1:]+p[:1]))
        h=next(size for size in range(1,n+1)
               if any(all(a in C or b in C for a,b in bad)
                      for C in combinations(vertices,size)))
        # Two disjoint exchange edges cannot be covered by one vertex.
        if h==1:
            assert not list(lib['witnesses'](p))
        table[len(units),len(midpoints),len(bad),h]+=1
    return table


def validate(n,rows):
    m=factorial(n-1)
    def total(fn):return sum(c*fn(*k) for k,c in rows.items())
    assert sum(rows.values())==m and all(c>0 for c in rows.values())
    assert total(lambda u,v,z,h:u)*(n-1)==2*n*m
    assert total(lambda u,v,z,h:v)*(n-2)==n*m
    assert total(lambda u,v,z,h:not z)==ref[n][4]
    assert total(lambda u,v,z,h:not u)==ref[n][0]
    assert total(lambda u,v,z,h:not u+v)==ref[n][5]
    one=total(lambda u,v,z,h:h==1)
    both=total(lambda u,v,z,h:h==1 and not u)
    assert (one,both)==anchors[n]
    assert both<=ref[n][2]<=ref[n][3]
    # Exact inversion at every mark multiplicity. In (r,s) coordinates
    # the per-cell contribution to the absolute sum is 2**(r+s).
    factorials=Counter()
    for (u,v,z,h),c in rows.items():
        assert u+v<=z and 1<=h<=max(1,z)
        for r in range(u+1):
            for s in range(v+1):
                factorials[r,s]+=comb(u,r)*comb(v,s)*c
    inverse=Counter()
    for (r,s),c in factorials.items():
        norm=0
        for i in range(r+1):
            for j in range(s+1):
                w=(-1)**(r+s-i-j)*comb(r,i)*comb(s,j)
                norm+=abs(w)
                inverse[i,j]+=w*c
        assert norm==1<<(r+s)
    original=Counter()
    for (u,v,z,h),c in rows.items():
        original[u,v]+=c
    assert inverse==original
    assert all(inverse[k]==original[k] for k in inverse.keys()|original.keys())
    # Check consecutive Bonferroni bounds as polynomials for every
    # u+v up to n, selecting j of the hits before excluding the rest.
    for j in range(n+1):
        for d in range(j,n+1):
            accum=0
            for k in range(j,d+1):
                accum+=(-1)**(k-j)*comb(k,j)*comb(d,k)
                assert (-1)**(k-j)*(accum-(d==j))>=0
            assert accum==(d==j)
    print(n,m,one,both,ref[n][3],total(lambda u,v,z,h:z>u+v),
          total(lambda u,v,z,h:h!=max(1,z)),flush=True)


def high_low():
    # Lee and Lee use one-based labels. All orders of the remaining
    # high labels are tested, including those not used in their construction.
    words=0
    for d in range(2,10):
        for high in permutations(range(d+2,2*d+1)):
            p=(d,)+tuple(x for i,h in zip(range(d-1,-1,-1),high+(d+1,)) for x in (h,i))
            assert sorted(p)==list(range(2*d+1))
            assert not list(lib['by_runs'](p))
            assert not list(lib['isolate'](p))
            words+=1
    assert words==sum(factorial(j) for j in range(1,9))
    print('Alternating low and high labels, smallest high last',words)


if __name__=='__main__':
    with TemporaryDirectory(prefix='covers-') as temp:
        exe=Path(temp)/'cover'
        other=Path(temp)/'cover_by_height'
        for program in (exe,other):
            sp.run(['g++','-std=c++17','-Wall','-Wextra','-O3','-UNDEBUG',
                    str(src/(program.name+'.cpp')),'-o',str(program)],check=True)
        print('N cyclic positive_h1 A_and_h1 D extra_bad_edges nontrivial_cover_savings')
        for n in anchors:
            output=sp.check_output([str(exe),str(n)],text=True)
            independent=sp.check_output([str(other),str(n)],text=True)
            assert independent==output,(n,'odd runs vs crossings')
            rows=Counter()
            for line in output.splitlines():
                u,v,z,h,c=map(int,line.split())
                assert (u,v,z,h) not in rows
                rows[u,v,z,h]=c
            if n<=9:
                assert rows==direct(n)
            validate(n,rows)
    high_low()
    print('[OK] Two cover enumerations, marks, sieve, cyclic weights and the torus-knot word pattern.')
