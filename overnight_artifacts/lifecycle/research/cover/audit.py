"""Compare the cover identities with slot counts, then reconstruct their series."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import permutations, combinations
from math import comb, prod, factorial
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit('Assertions required.')
path=Path(__file__).resolve().parent
other=run_path(str(path/'transfer.py'))


def fall(n,k):
    return prod(n-h for h in range(k))


def slots(file):
    table=defaultdict(lambda:defaultdict(F))
    seen=set()
    for line in Path(file).read_text().splitlines():
        n,k,r,L,s,w,negative,ways=map(int,line.split())
        assert 1<=k<=4 and 0<=L<=min(k,2) and 0<=r<=k-L and 0<=w<=k-r and ways>0
        assert 2<=s<=min(n,3*k+2*L-r) and (w or negative==k%2)
        key=(n,k,r,L,s,w,negative)
        assert key not in seen and negative in (0,1)
        seen.add(key)
        # Select one of k events and set its start height to zero.
        table[n][k,r,L,w]+=F((-1)**negative*n*ways,k*fall(n-1,s-1))
    assert set(table)==set(range(9,44,2))
    return {n:{key:v for key,v in t.items() if v} for n,t in table.items()}


def sample9():
    # Directly thin the actual marked graph of every cyclic word.
    n=9
    fall9=factorial(8)
    result=Counter()
    for tail in permutations(range(1,n)):
        p=(0,)+tail
        unit=sum((a-b)%n in (1,n-1) for a,b in zip(p,tail+(0,)))
        e=[]
        for i,m in enumerate(p):
            y=p[i+1:]+p[:i]
            pairs=[{a,b} for a,b in zip(y[::2],y[1::2])]
            if {(m-1)%n,(m+1)%n} in pairs:
                e.append((0,(m-1)%n,(m+1)%n))
                if {(m-2)%n,(m+2)%n} in pairs:
                    e.append((1,(m-2)%n,(m+2)%n))
        L=sum(t[0] for t in e)
        for size in range(min(4,len(e))+1):
            for kept in combinations(e,size):
                l=sum(t[0] for t in kept)
                if l>2:
                    continue
                vertices=set(v for a,b,c in kept for v in (b,c))
                w=next(t for t in range(size+1) if any(all(
                    a in cov or b in cov for _,a,b in kept) for cov in combinations(vertices,t)))
                for k in range(max(size,1),5):
                    for j in range(l,min(2,k,L)+1):
                        z=k-size-(j-l)
                        if z>=0:
                            for r in range(z+1):
                                v=comb(L-l,j-l)*comb(unit,r)*comb(len(e)-L-(size-l),z-r)
                                result[k,r,j,w]+=(-1)**(k-size)*v
    return {key:F(v,fall9) for key,v in result.items() if v}


def interpolate(tab):
    # Exact forward differences on the odd sizes 17,19,...,43.
    # Common denominator degree <=2k+2L-r, at most twelve.
    expn=defaultdict(F)
    expn[0,0,0]=F(1)
    keys=set(key for n in range(17,44,2) for key in tab[n])
    for key in sorted(keys):
        k,r,L,w=key
        m=2*k+2*L-r
        sample=range(17,44,2)
        vals=[tab[n].get(key,0)*fall(n-1,m) for n in sample]
        # L distinct internal edges cost one order each, or the height
        # component count pays the same cost when V is already selected.
        num=Counter()
        basis=Counter({0:F(1)})
        for j in range(m-L+1):
            for i,v in basis.items():
                num[i]+=v*vals[0]
            vals=[v-u for u,v in zip(vals,vals[1:])]
            h=Counter()
            for i,v in basis.items():
                h[i]-=F(17+2*j,2*j+2)*v
                h[i+1]+=v*F(1,2*j+2)
            basis=h
        assert vals and not any(vals)
        assert all(sum(n**i*v for i,v in num.items())==tab[n].get(key,0)*fall(n-1,m) for n in sample)
        c=[num[m],num[m-1],num[m-2]]
        for i in range(1,m+1):
            c[1]+=i*c[0]
            c[2]+=i*c[1]
        for d,v in enumerate(c):
            assert d>=L or v==0
            expn[d,k,w]+=v
    return expn


def polynomial(expn):
    # Divide by exp(u*(w-3)) recursively, in place of multiplying by
    # the inverse series as in the gap calculation.
    p=Counter(expn)
    for d in range(3):
        for k in range(1,5):
            for w in range(k+1):
                for t in range(1,k+1):
                    for h in range(min(w,t)+1):
                        p[d,k,w]-=p[d,k-t,w-h]*F(comb(t,h)*(-3)**(t-h),factorial(t))
    return {key:v for key,v in p.items() if v}


def identities(p):
    # Coefficients are ordered by degree in w. Missing terms vanish.
    coefs={(0,0):[1],(1,1):[-5,3],(1,2):[F(-3,2),F(-1,2)],
           (2,1):[-12,10],(2,2):[F(21,2),-14,F(3,2)],
           (2,3):[F(45,4),F(-55,4),F(17,2),-4],
           (2,4):[F(9,8),F(3,4),F(1,8)]}
    assert p=={(d,k,w):c for (d,k),seq in coefs.items() for w,c in enumerate(seq)}
    # Test the conditional generating functions in t=w-1. First multiply
    # by the denominator (including the three-edge exits for D).
    full=Counter()
    for (d,k,w),c in p.items():
        for i in range(w+1):
            full[d,i]+=c*comb(w,i)
    # t(4+5(1+t)+3(1+t)^2)
    for i,a in enumerate((0,12,11,3)):
        full[2,i]+=a
    for label,loss,coef in (
            ('A',0,[F(53,4),F(73,8),-1]),
            ('D',6,[F(5,4),F(25,8),-1])):
        condition={(0,0):1,(1,1):F(5,2),**{(2,i+1):a for i,a in enumerate(coef)}}
        raw=Counter()
        for (d,i),c in condition.items():
            raw[d,i]+=c
            raw[d+1,i]-=4*c
            raw[d+2,i]-=loss*c
        for i in range(3):
            raw[2,i]+=loss*comb(2,i)
        assert all(raw[d,i]==full[d,i] for d in range(3) for i in range(5))
        # P(tau<=1) uses the constant plus linear coefficient of the PGF.
        h=[sum(b*(2-i)*(-1)**i for (j,i),b in condition.items() if d==j)
           for d in range(3)]
        assert h==[2,-F(5,2),F(-57 if label=='A' else -9,4)]
        print('h=1 given',label,*h)
    assert [sum((-1)**i*full[d,i] for i in range(5)) for d in range(3)]==[1,F(-13,2),F(55,8)]
    print('C has normalized coefficients 1 -13/2 55/8.')


def disjoint_tests(tab,ordinary):
    # w=1 kills every family with a V or L. With L=0 and w=0,
    # only the empty subfamily is retained, giving the mixed moments.
    moments=run_path(str(path/'cross.py'))['read_rows'](ordinary)
    for n,rows in tab.items():
        for k in range(1,5):
            for r in range(k+1):
                for L in range(min(2,k-r)+1):
                    total=sum(rows.get((k,r,L,w),0) for w in range(k-r+1))
                    if k!=r:
                        assert total==0,(n,k,r,L,total)
                    if L==0 and n in moments:
                        v=F((-1)**k*2**r,factorial(r)*factorial(k-r))*moments[n][r,k-r]
                        assert rows.get((k,r,L,0),0)==v
                        if k==r:
                            assert total==v
    print('w=1 cancellations at 18 odd sizes and w=0,L=0 mixed moments across 9..31 agree.')


def main(raw,ordinary):
    table=slots(raw)
    disjoint_tests(table,ordinary)
    assert table[9]==sample9()
    print('All 40320 cyclic words at 9 agree under arbitrary thinning through degree four.')
    data=other['collect']()
    for n in range(17,44,2):
        t=other['evaluate'](data,n)
        assert t==table[n],(n,{k:(t.get(k),table[n].get(k)) for k in t.keys()|table[n].keys()
                                 if t.get(k)!=table[n].get(k)})
    print('14 odd sizes, 17..43. Every weight by family size, U count, L count and cover degree agrees.')
    p=polynomial(interpolate(table))
    identities(p)
    assert p==other['recover'](data)
    other['summarize'](p)
    print('[OK] Exact slot interpolation agrees with interval and parity enumeration.')


if __name__=='__main__':
    main(sys.argv[1],sys.argv[2])
