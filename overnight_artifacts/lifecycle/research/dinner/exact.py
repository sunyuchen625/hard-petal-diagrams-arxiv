"""Independent integer and rational checks of the finite-bounds note.

Run with python3 -I from the repository root. This script does not import
the symbolic argument in algebra.py. It uses the two earlier single-mark
counts as an independent check of the primary, analytic argument.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, comb, prod
from runpy import run_path

if not __debug__:
    raise SystemExit('Assertions required.')


def fall(t,k):
    return prod(range(t-k+1,t+1))


def circles():
    a=[0,0,0,0,0,2,6,46,354]
    values=run_path('scripts/verify_overnight_frequency.py')
    for n in range(9,1002):
        a.append((n+2)*a[-1]-(3*n-10)*a[-2]-8*a[-3]+(4*n-19)*a[-4]-
                 (n-2)*a[-5]-(n-6)*a[-6]-8*(-1)**n)
    # Page 118, first column. Each polygon has two directed cycles.
    assert a[3:12]==[2*x for x in (0,0,1,3,23,177,1553,14963,157931)]
    for i in range(6,1000):
        assert (a[i+2]*(i*i-3*i-1)-a[i+1]*(i**3-2*i*i-2*i-9)
                -4*a[i]*(i-3)*(i+2)+2*a[i-1]*(i-4)*(i*i-i-3)
                -a[i-2]*(i*i-3*i-1)-a[i-3]*(i-3)*(i*i-i-3))==0
    assert a[2]==0 and 9*(a[7]-a[3])-56*a[6]-56*a[5]+34*a[4]-34*a[2]==-34
    linear=sum(all(abs(x-y)!=1 for x,y in zip(p,p[1:])) for p in permutations(range(4)))
    assert linear==2 and a[4]==0
    print('Poulet pp. 118, 120-121. Oriented/unoriented counts and both boundaries checked.')
    # Positive rational Taylor sums give 1/hi < exp(-2) < 1/lo.
    lo=sum(F(2**i,factorial(i)) for i in range(35))
    hi=lo+F(2**35,factorial(35))*F(18,17)
    assert sum(F(2**i,factorial(i)) for i in range(9))==F(2327,315)>F(96,13)
    assert 7<lo<hi<8
    for n in range(3,len(a)):
        if n<=85 or n in (100,101,151,201,301,401,501):
            assert a[n]==values['bounded'](n)
        if n<=9:
            direct=sum(all((p[i]-p[i-1])%n not in (1,n-1) for i in range(n))
                       for tail in permutations(range(1,n)) for p in [(0,*tail)])
            assert a[n]==direct
        if n>=8:
            A=n*n-7*n+9
            C=n*n-5*n+3
            assert (A*(a[n]-a[n-4])==(n**3-8*n*n+18*n-21)*a[n-1]+
                    4*n*(n-5)*a[n-2]-2*(n-6)*C*a[n-3]+(n-5)*C*a[n-5])
        if n>6:
            d=a[n]-(n-1)*a[n-1]
            assert 0<n*(n-5)*d<4*(n-1)*a[n-1]
        p=F(a[n],factorial(n-1))
        assert p < 1/hi
        if n>=5:
            assert F(n-4,n)/lo<p
        if n in (5,6,7,8,9,10,11,12):
            print(n,a[n],p,F(n,n-4)*p)
        if n in (25,101,501,1001):
            for z in (lo,hi):
                scaled=n**5*(p*z-1+F(4,n)-F(20,3*n**3)-F(58,3*n**4))
                assert F(796,15)<scaled<F(796,15)+F(250,n)
            print('scaled fifth term between',F(796,15),'and',F(796,15)+F(250,n),'at',n)
    print('Circle conditions through 1001. Five- and six-lag recurrences agree.')
    assert F(2,24)>F(6,120)  # monotonicity cannot start at 5


def matching_rate(seq):
    @lru_cache(None)
    def count(rem):
        if not rem:
            return 1
        return sum(count(rem[1:i]+rem[i+1:]) for i in range(1,len(rem))
                   if rem[i]!=rem[0]+1)
    return F(count(tuple(seq)),prod(range(1,len(seq),2)))


def bounds(p):
    f=F(1,3)+F((p-4)*(p-6),24*(p-1)*(p-3))
    g=F(1,3)+F(p*(p+2),24*(p*p-1))
    return f,g


def pairs():
    for p in range(4,18,2):
        seq=list(range(p+1))
        f,g=bounds(p)
        full=matching_rate(seq[:-1])
        punctured=sum(matching_rate(seq[:i]+seq[i+1:]) for i in range(p+1))/(p+1)
        assert full<=f and punctured<=g
        if p in (4,6,8):
            assert full==f and punctured==g
        print('matched interval',p,full,punctured)
    for p in range(4,104,2):
        for q in range(p,104,2):
            f,g=bounds(p)
            a,b=bounds(q)
            h=(q+1)*f*b+(p+1)*a*g
            assert h<=(p+q+2)*F(9,64)-F(1,16)
            if p==q:
                assert (p+1)*f*g<=(p+1)*F(9,64)-F(1,32) and h==2*(p+1)*f*g
    # The weight saving is halved when only the central size occurs.
    assert F(5,3)*F(2,5)==F(2,3)>F(5*9,64)-F(1,16)
    assert F(5,3)*F(2,5)<=F(5*9,64)-F(1,32)
    # Even after averaging over holes in one orientation the internal
    # matching probability need not be bounded by 9/64.
    assert matching_rate(range(12))*F(2,5)==F(1462,10395)==F(9,64)+F(13,665280)
    assert matching_rate((1,2,4,5))==F(2,3)>F(13,32)
    # Test failures of an estimate used before averaging. The two
    # reserved slots can be interchanged or flipped independently.
    script=run_path('scripts/verify_overnight_manuscript.py')
    # The a=3 classification requires A_N. Here J={2,3,4} and
    # the base height is 2. The remaining pair {3,4} is a unit edge.
    w=(2,0,6,1,5,3,4,7,8,9,10)
    assert (2,0,5) in script['exchanges'](w) and w[5:7]==(3,4)
    assert (3,1,4) not in script['exchanges'](w)
    tally=Counter()
    total=Counter()
    for rev,t1,t2 in product((False,True),repeat=3):
        o=(0,7)[::-1] if t1 else (0,7)
        i=(1,6)[::-1] if t2 else (1,6)
        if rev:
            o,i=i,o
        for s in permutations(range(2,6)):
            for l in permutations((8,9,11,12)):
                w=(10,)+s[:2]+l[:2]+i+l[2:]+s[2:]+o
                assert (10,0,6) in script['exchanges'](w)
                total[rev]+=1
                tally[rev]+=all((w[j]-w[j-1])%13 not in (1,12) for j in range(13))
    assert total=={False:2304,True:2304} and tally=={False:512,True:216}
    assert F(sum(tally.values()),sum(total.values()))==F(91,576)>F(9,64)
    print('N=13 allowed in both orders and all orientations:',dict(tally),'out of',dict(total))


def paths(k):
    # Select i=0,...,4 internal edges of three stretches on k positions.
    # Each run of selected edges contributes a factor of two.
    # Each position edge is labelled by its lower position.
    lengths=[(a,b,k-a-b) for a in range(2,k,2) for b in range(a,k,2) if b<=k-a-b]
    for triple in lengths:
        edges=set(range(k))-set((triple[0]-1,k-triple[2]-1,k-1))
        counts=[sum(2**sum(j-1 not in s for j in s) for s in combinations(edges,i))
                for i in range(5)]
        # Directly permute the eight heights to check the binomial moments.
        if k==8:
            dist=Counter(sum(abs(y[i+1]-y[i])==1 for i in edges)
                         for y in permutations(range(k)))
            assert all(counts[i]*factorial(k-i)==sum(comb(j,i)*v for j,v in dist.items())
                       for i in range(5))
        B=sum((-1)**i*F(v,fall(k,i)) for i,v in enumerate(counts))
        u=k-6
        ref=u**4+6*u**3+89*u**2+204*u+402+6*(u-7)*(triple.count(2)-2)
        assert 3*fall(k,4)*B==ref
        yield B


def estimate():
    counts=run_path('overnight_artifacts/lifecycle/research/marked_series.py')['counts']
    for n in range(9,502,2):
        r=n-5
        m=r//2
        W=F(n*n,(n-2)*(n-4))
        H=W*F(m*m,(m+1)*(m+2))
        assert H==F((r*(r+5))**2,fall(r+4,4))<1
        if n<=65:
            # Count the oriented E0 arrangements left by the prefilter.
            num=den=0
            for a in range(m+1):
                for b in range(m+1-a):
                    c=m-a-b
                    for order in (13,31):
                        den+=1
                        num+=bool(c and (b or order==13))
            assert H==W*F(num,den)
        if n<=11:
            b=F(1,3)
        else:
            u=r-6
            d=2 if u>=8 else (12-r)//2
            b=F(u**4+6*u**3+89*u*u+204*u+402+6*(u-7)*(d-2),3*fall(r,4))
            if n<=31:
                assert b==max(paths(r))
            if n>=19:
                assert b+F(8,5*(r-1))<F(1,3)
        tail=sum((F(comb(m,t),comb(2*m,2*t))*((n-3)//2 if 2*t==m else n-3)
                  for t in range(2,m//2+1)),F(0))
        if m>=4:
            f2=F(comb(m,2),comb(r,4))
            f3=F(comb(m,3),comb(r,6))
            plain=sum((F(comb(m,t),comb(r,2*t)) for t in range(2,m//2+1)),F(0))
            upper=f2+F(m-4,2)*f3
            assert plain<=upper<=F(8,(r-1)*(r+2))
            assert (upper==F(8,(r-1)*(r+2)))==(m in (6,7))
            assert tail<=(r+2)*plain
        else:
            assert tail==0
        assert tail<=F(8,r-1)
        T=F(9,64)*W*tail
        assert H*b+T<F(1,3)
        if n>=19:
            assert T<=F(9,8)*W/(r-1)<F(8,5*(r-1))
        else:
            assert F(1,3)-H*b-T=={9:F(8,105),11:F(19,420),13:F(1499,181440),
                                       15:F(279,112112),17:F(10027,686400)}[n]
            print('N, majorant for scaled loss, margin',n,H*b+T,F(1,3)-H*b-T)
        # Second proof: exact single-mark count through 63, then compare
        # the residual permutation with a circle on n-5 letters.
        if n<=65:
            E=F(n*n*counts[r],factorial(n-1))
            assert E<=H*b and E<F(1,6) and T<F(1,6)
        if n>=65:
            # Deleting the five special positions leaves the uniform
            # r-permutation. Closing it introduces up to three reading
            # seams plus the new height edge {5,n-1}, costing <=8/(r-1).
            assert W*(F(1,7)+F(8,r-1)+F(9,8*(r-1)))<F(1,3)
    assert F(4*315,2327)+F(1,3)<F(7,8)
    print('Two bounds for the loss. Small, transition and large cases passed.')


if __name__=='__main__':
    circles()
    pairs()
    estimate()
    print('[OK] Pointwise bounds, normalized counts and rejection controls.')
