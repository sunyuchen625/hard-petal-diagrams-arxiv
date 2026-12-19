"""Finite controls for the second-order term of A intersect B.

Count the A-words marked at one specified short exchange exactly in two
ways. For *two* disjoint marks count compatible placements before imposing
A. See the derivation in the innovation report. No sampling or fitting.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit('Run without optimization')


def poly(*factors):
    result={(0,0):1}
    for f in factors:
        new=defaultdict(int)
        for (a,b),x in result.items():
            for (c,d),y in f.items():
                new[a+c,b+d]+=x*y
        result={e:y for e,y in new.items() if y}
    return result


def marked(maximum):
    # m=(N-5)/2. H=(1-Xz)/D and J=(1-(1+2z)X)/D.
    # For even gaps the series is 4 H (2H-1) (J-1).
    d={(0,0):1,(1,0):-1,(1,1):-4,(1,2):-1,(2,2):1}
    den=poly(d,d,d)
    assert den.pop((0,0))==1 and min(a for a,b in den)>0
    num=poly({(0,0):4,(1,1):-4},
             {(0,0):1,(1,0):1,(1,1):2,(1,2):1,(2,2):-1},
             {(1,1):2,(1,2):1,(2,2):-1})
    values={}
    fac=[factorial(i)*(-1)**i for i in range(maximum)]
    for m in range((maximum-5)//2+1):
        row=[num.get((m,j),0) for j in range(2*m+1)]
        for (a,b),x in den.items():
            if a>m:
                continue
            for j,y in enumerate(values[m-a]):
                row[j+b]-=x*y
        assert all(x>=0 for x in row)
        values[m]=row
        if m>=6:
            del values[m-6]
        yield 2*m+5,sum(x*y for x,y in zip(row,fac))


def dynamic(N):
    # Start with 2, then place successive slots. A remaining distinguished
    # label can only be used with its designated partner. This calculation
    # never uses inclusion-exclusion or the generating function.
    mate={0:4,4:0,1:3,3:1}
    def ok(x,y):
        return abs(x-y) not in (1,N-1)
    @cache
    def rec(last,avail):
        if not avail:
            return int(ok(last,2))
        count=0
        for a in range(N):
            if not (avail>>a)&1 or not ok(last,a):
                continue
            rem=avail^(1<<a)
            if a in mate:
                b=mate[a]
                assert (rem>>b)&1
                if not ok(a,b):
                    assert N==5 and {a,b}=={0,4}
                    continue
                count+=rec(b,rem^(1<<b))
            else:
                for b in range(5,N):
                    if (rem>>b)&1 and ok(a,b):
                        count+=rec(b,rem^(1<<b))
        return count
    result=rec(2,((1<<N)-1)^4)
    rec.cache_clear()
    return result


def seams(n):
    N=2*n+1
    M=N-5
    cases=joins=0
    incident=[0]*6
    for i,j in permutations(range(n),2):
        for s,t in product(range(2),repeat=2):
            pos=[2*i+1+s,2*j+1+t,0,2*j+2-t,2*i+2-s]
            pinned=set(pos)
            assert len(pinned)==5
            joins+=sum((u+1)%N not in pinned for u in pinned)
            for h in range(4):
                incident[h+1]+=M*(abs(pos[h]-pos[h+1]) in (1,N-1))
            for h,index in ((0,0),(4,5)):
                incident[index]+=sum((pos[h]+delta)%N not in pinned for delta in (-1,1))
            cases+=1
    assert F(joins,cases)==3-F(12,N-1)
    assert [F(k*(N-1),M*cases) for k in incident]==[1,1,2,2,1,1]
    if N<=25:
        uncond=[sum((u+1)%N not in S for u in S) for S in combinations(range(N),5)]
        assert F(sum(uncond),len(uncond))==5-F(20,N-1)


def two_marks(n):
    # The two supports are disjoint. Leave all heights outside them free.
    N=2*n+1
    count=0
    for i,j in combinations(range(n),2):
        s={0,2*i+1,2*i+2,2*j+1,2*j+2}
        for b in range(1,N):
            if b in s:
                continue
            forbidden={((x-b)%N-1)//2 for x in s}
            a=n-len(forbidden)
            if n<=10:
                usable=[{(b+2*i+1)%N,(b+2*i+2)%N} for i in range(n)]
                assert a==sum(pair.isdisjoint(s) for pair in usable)
            count+=a*(a-1)
    p=F(2*16*count,prod(range(N-9,N)))
    den=prod(range(N-9,N-1))
    assert F(16*(n-1)*(n-2)*(n-5)*(n-6),den)<=p<=F(16*n**4,den)
    # A second count. Once both basepoints are deleted the two matchings
    # share j slots. The other k-j slots on either side alternate on a path.
    # For each j there are two distances. First select two unordered slots.
    k=n-1
    weights=(comb(k+1,3)+comb(k,2)+k-1,
             comb(k,3)+(k-2)*(k-1),comb(k-1,3))
    assert sum(weights)==(k+1)*comb(k,2)
    slots=sum(w*(k-i)*(k-i-1) for i,w in enumerate(weights,2))
    assert count==2*slots
    assert p==F(3*N*N-24*N+53,3*prod(N-i for i in (1,2,3,4,6,8)))
    return p


def shifted_polynomial():
    # Denominator d is positive at and above 15. Check the polynomial
    # identities certifying 0 < N(N^4 p - 1) < 47 without a CAS.
    v={(0,0):15,(1,0):1}
    denom=poly({(0,0):3},*({(0,0):15-i,(1,0):1} for i in (1,2,3,4,6,8)))
    first=poly(v,v,v,v)
    num=poly(first,{(2,0):3,(1,0):66,(0,0):368})
    diff={m:num.get(m,0)-denom.get(m,0) for m in num.keys()|denom.keys()}
    scaled=poly(v,diff)
    ceiling={m:47*k-scaled.get(m,0) for m,k in denom.items()}
    assert set(scaled)<=set(denom)
    assert all(k>=0 for k in diff.values()) and diff[0,0]>0
    assert all(k>0 for k in ceiling.values())
    assert scaled[6,0]==16*denom[6,0]
    print('47d - N(N^4 numerator - d) in increasing powers of N-15',
          [ceiling[i,0] for i in range(7)])


if __name__=='__main__':
    ref=run_path(str(Path(__file__).with_name('verify_overnight_frequency.py')))['expected']
    lo=sum(F((-2)**k,factorial(k)) for k in range(80))
    hi=lo+F(2**80,factorial(80))
    for N,W in marked(1001):
        assert W>=0
        if N>=7:
            assert W<=factorial(N-1)//((N-2)*(N-4))
        if N in ref:
            assert W*N==ref[N][-1]
        if N<=17:
            direct=dynamic(N)
            assert direct==W
            print(N,'A and E0, independent counts',direct,W,flush=True)
        if N in (21,41,81,161,321,501,1001):
            p=F(N*W,factorial(N-1))
            x,y=(N*N*(p/c-F(1,N)) for c in (hi,lo))
            print(N,'rescaled marked second coefficient',float(x),float(y))
            assert 2-F(100,N)<x<y<2+F(100,N)
    for n in range(3,61):
        seams(n)
    print('All six incident probabilities and new joins from N=7 through 121.')
    shifted_polynomial()
    for n in [5,6,7,8,9,10,20,40,80,160]:
        N=2*n+1
        p=two_marks(n)
        print(N,'rescaled two disjoint marks',float(p*N**4))
        if N<15:
            # Counterexamples to extending a trial bound to all disjoint
            # supports. No pair of starts then has circular distance >6.
            assert N//2<=6 and N*(p*N**4-1)>60
            assert p=={11:F(19,28350),13:F(31,155925)}[N]
        else:
            assert abs(p*N**4-1)<F(60,N)
            assert 0<N*(p*N**4-1)<47
    assert 2*3-8==2*5-12
    assert 6-4-F(1,2)==F(3,2)
    print('[OK] Single mark, seam and double-mark controls for the written asymptotics.')
