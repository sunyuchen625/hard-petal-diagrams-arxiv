"""The four edges in S4, escape after exchanges and the circular expansion.

The slot calculation averages over placements of the prescribed pairs,
without filtering out words with common adjacencies.  The two C++ censuses
independently enumerate the words *after* imposing A.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without optimization")
here = Path(__file__).parent
env = run_path(str(here / 'verify_overnight_frequency.py'))
neighbours, gaps, bounded = (env[k] for k in ('neighbours','gaps','bounded'))
witnesses = run_path(str(here / 'verify_overnight_petaluma.py'))['witnesses']


def placements(n):
    N = 2*n+1
    # Work directly with the positions of 0,...,4 in a word starting with 2.
    base_left = base_right = external_left = external_right = 0
    cases = 0
    for i,j in permutations(range(n),2):
        for s,t in product(range(2),repeat=2):
            x, y, u, v = 2*i+s+1,2*i+2-s,2*j+t+1,2*j+2-t
            occupied = {0,x,y,u,v}
            base_left += x in (1,N-1)
            base_right += y in (1,N-1)
            external_left += (2*u-v)%N not in occupied
            external_right += (2*v-u)%N not in occupied
            cases += 1
    total = cases*factorial(N-5)
    assert F(total,factorial(N-1)) == F(1,(N-2)*(N-4))
    assert base_left == base_right and F(base_left,cases) == F(2,N-1)
    assert external_left == external_right and F(external_left,cases*(N-5)) == F(1,N-1)
    assert F(base_left+base_right,cases)+F(external_left+external_right,cases*(N-5)) == F(6,N-1)
    # Pull back every unit edge through the swap, excluding pre-existing units.
    trans = {0:1,1:0,3:4,4:3}
    unit = {frozenset((i,(i+1)%N)) for i in range(N)}
    pulled = {frozenset(trans.get(a,a) for a in edge) for edge in unit}
    assert pulled-unit == {frozenset(e) for e in ((0,2),(4,2),(1,N-1),(3,5))}


def test_paths():
    examples = [(0,2,4,9,7,10,6,1,3,8,5), (3,0,6,9,12,4,2,7,10,5,1,8,11)]
    for p in examples:
        assert not gaps(p)
        step = set(neighbours(p))
        assert len(step)==2 and not any(map(gaps,step))
        assert any(gaps(q) for r in step for q in neighbours(r))
        print(len(p),'two exchanges needed:',p,'first switches',sorted(witnesses(p)))
    p = examples[-1]
    assert {(x,a) for x,a,h in witnesses(p)} == {(0,3),(1,1)}
    t = tuple({0:1,1:0,5:6,6:5}.get(i,i) for i in p)
    v = tuple({1:2,2:1,4:5,5:4}.get(i,i) for i in t)
    assert (1,1) in {(x,a) for x,a,h in witnesses(t)}
    assert v[:3]==(3,2,4) and gaps(v)==1
    # The two swaps of nested pairs generate all six permutations of the three pairs.
    def permute(q,op):
        return tuple(op.get(i,i) for i in q)
    seed=tuple(range(7))
    states={seed}
    while True:
        old=len(states)
        states |= {permute(q,op) for q in states
                   for op in ({1:2,2:1,4:5,5:4},{0:1,1:0,5:6,6:5})}
        if len(states)==old:
            break
    assert len(states)==6
    for q in states:
        assert q[3]==3 and {frozenset((q[i],q[6-i])) for i in range(3)} == {
            frozenset((i,6-i)) for i in range(3)}


def falling(k,j):
    return 0 if k<j else factorial(k)//factorial(k-j)


def second_term():
    # Select k edges of a cyclic graph. W counts selected neighboring edge pairs.
    # S_k/(2^k/k!) = N/(N-k) E[2^(-W)]. Check the first two factorial moments
    # and the signed Taylor remainder with the exact circular run counts.
    for n in range(7,84,2):
        for k in range(1,min(n,13)):
            weights = {k-r:n*comb(k-1,r-1)*comb(n-k-1,r-1)//r
                       for r in range(1,min(k,n-k)+1)}
            den = comb(n,k)
            assert sum(weights.values())==den
            def moment(j):
                return F(sum(c*comb(w,j) for w,c in weights.items()),den)
            assert moment(1)==F(falling(k,2),n-1)
            assert moment(2)==F(2*falling(k,3)+falling(k,4),2*(n-1)*(n-2))
            exact=sum(F(c,den*(1<<w)) for w,c in weights.items())
            assert 0<=1-moment(1)/2+moment(2)/4-exact<=moment(3)/8
            a=F(falling(k,2),2)
            b=F(2*falling(k,3)+falling(k,4),8)
            assert k*k-(k+1)*a+b==k-a-F(falling(k,3),4)+F(falling(k,4),8)
    z=-2
    assert z-F(z*z,2)==-4
    assert z-F(z*z,2)-F(z**3,4)+F(z**4,8)==0
    lo=sum(F((-2)**k,factorial(k)) for k in range(80))
    hi=lo+F(2**80,factorial(80))
    for n in (21,41,81,161,321,501):
        p=F(bounded(n),factorial(n-1))
        x,y=[n*n*(p/c-1+F(4,n)) for c in (hi,lo)]
        print('N',n,'N^2 [P(A)/exp(-2) - 1 + 4/N]',float(x),float(y))
        assert 0<x<y<F(9,n)


if __name__=='__main__':
    for n in range(3,61):
        placements(n)
    test_paths()
    second_term()
    print('[OK] Unconditioned fibres for the four additional edges, N=7,9,...,121.')
    print('[OK] Two delayed exits, six nested-pair permutations, circular second coefficient.')
