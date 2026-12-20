"""Finite and symbolic checks for the distribution of a consecutive stack."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, prod
import sys

if not __debug__:
    raise SystemExit('Assertions required.')


def probability(c,m,q):
    n=2*m+2*c+1
    den=(n-1)*prod(n-2*i for i in range(1,c))
    return F(2*(q+c)*comb(m,q),den*comb(2*m+1,2*q))


def tail(c,m,q,k):
    if k>m-q+1:
        return F(0)
    return F(comb(m+c-k,q+c-1),comb(m+c-1,q+c-1))


def scan(p):
    N=len(p)
    n=N//2
    # Certify every radius interval centred at height zero by the
    # literal chord matching and the endpoint separation test.
    counts=Counter()
    for b in range(N):
        cycle=p[b+1:]+p[:b]
        mate=dict(zip(cycle[::2],cycle[1::2]))
        mate.update({x:y for y,x in mate.items()})
        length=0
        for r in range(1,n+1):
            if mate.get(r)==N-r and all(r<y<N-r for x,y in mate.items() if r<x<N-r):
                length+=1
                for c in range(1,length+1):
                    counts[c,n-r]+=1
            else:
                length=0
    return counts


def compare(N):
    n=N//2
    data=Counter()
    for rest in permutations(range(1,N)):
        for (c,q),k in scan((0,)+rest).items():
            data[c,q,k]+=1
    all_moves=all_bad=all_witnesses=0
    for c in range(1,n+1):
        m=n-c
        for q in range(m+1):
            v=factorial(N-1)*probability(c,m,q)
            assert v.denominator==1
            for k in range(1,m-q+2):
                expected=v*(tail(c,m,q,k)-tail(c,m,q,k+1))
                assert data.pop((c,q,k),0)==expected
                if c==1:
                    all_bad+=N*expected
                if c==2:
                    all_moves+=N*expected
                    all_witnesses+=N*k*expected
    assert not data
    print('N',N,'bad',all_bad,'moves',all_moves,'witnesses',all_witnesses)


def barriers(c,m):
    # For one fixed order of the c-1 intervening labelled blocks,
    # insert the barriers at all possible places. A base is tried
    # literally. Its two sides must split into monochromatic pairs.
    length=2*m+c
    hist=Counter()
    relevant=0
    for bars in combinations(range(length),c-1):
        free=tuple(i for i in range(length) if i not in bars)
        for j in range(m+1):
            for choice in combinations(free,2*j):
                colours=tuple(2 if i in bars else int(i in choice) for i in range(length))
                count=0
                for hole in free:
                    if colours[hole]!=0:
                        continue
                    first=-1
                    for i,t in enumerate(colours):
                        if t==2 or i==hole:
                            if first>=0:
                                break
                        elif first<0:
                            first=t
                        elif first==t:
                            first=-1
                        else:
                            break
                    else:
                        count+=first<0
                hist[j,count]+=1
                relevant+=1
    for q in range(m+1):
        total=comb(length,c-1)*comb(2*m+1,2*q)
        valid=(q+c)*comb(m+c-1,c-1)*comb(m,q)
        assert hist.pop((q,0),0)==total-valid
        assert F(valid,total)*F(2**c,prod(2*m+2*c-i for i in range(c)))==probability(c,m,q)
        for k in range(1,m-q+2):
            assert hist.pop((q,k),0)==valid*(tail(c,m,q,k)-tail(c,m,q,k+1))
    assert not hist
    return relevant


def recurrence():
    H=F()
    for m in range(100):
        g=[F(comb(m,j),comb(2*m+1,2*j)) for j in range(m+1)]
        if m:
            H=(1+(m+1)*H)/(2*m+1)
        assert g[1:]==g[1:][::-1] and H==sum(g[1:])
        for c in (1,2,3,5,8,13):
            n=2*m+2*c+1
            if n<5:
                continue
            # Mean over certificates. Fix the base height and use
            # independent, uniformly chosen pair slots instead of runs.
            hits=F()
            for q in range(m+1):
                t=probability(c,m,q)
                u=sum(tail(c,m,q,k) for k in range(1,m-q+2))
                assert u==F(m+c,q+c)
                by_base=F((2*m+1-2*q)*comb(m,q),comb(2*m,2*q)*prod(n-2*i for i in range(1,c+1)))
                assert t*u==by_base
                hits+=t*n
            assert hits==n*(2*c+(m+1+2*c)*H)/((n-1)*prod(n-2*i for i in range(1,c)))
    print('Uniform slot count, positive tail and recurrence agree at m=0..99 and c in 1,2,3,5,8,13.')


def limits():
    # Rational expansion at N=infinity, including a long-tail check.
    from sympy import symbols, series, expand
    z=symbols('z')
    for c,coefs in ((1,(3,11,63)),(2,(0,5,27,167))):
        m=(1/z-2*c-1)/2
        n=1/z
        g=[1]
        for j in range(1,5):
            g.append(g[-1]*(2*j-1)/(2*m-2*j+3))
        h=2*sum(g[1:])
        den=(n-1)*prod(n-2*i for i in range(1,c))
        expr=n*(2*c+(m+1+2*c)*h)/den
        res=expand(series(expr,z,0,len(coefs)).removeO())
        assert res==sum(v*z**j for j,v in enumerate(coefs))
        print('Stack length',c,'expected number, through degree',len(coefs)-1,res)
        if c==2:
            long=n*(8*g[2]+(m+5)*(h-2*g[1]-2*g[2]))/den
            assert expand(series(long,z,0,4).removeO())==39*z**3
            assert expand(series(8*n*g[2]/den,z,0,4).removeO())==24*z**3
            assert expand(series(2*m*n*g[3]/den,z,0,4).removeO())==15*z**3


def small_matchings(values):
    if not values:
        yield ()
        return
    for j in range(1,len(values)):
        for others in small_matchings(values[1:j]+values[j+1:]):
            yield ((values[0],values[j]),)+others


def tails():
    vals=[]
    for a in (4,5):
        J=set(range(2,a+2))
        valid=count=forced=0
        for base in sorted(J) if a%2 else (None,):
            for matching in small_matchings(sorted(J-{base})):
                count+=1
                if any(x+1==y for x,y in matching):
                    continue
                valid+=1
                edges=set(matching)|{(0,a+3),(1,a+2)}
                marks=[x for x in range(a) if {(x,x+4),(x+1,x+3)}<=edges]
                if marks:
                    assert a==5 and marks==[2] and base==4
                    forced+=1
        vals.append((count,valid,forced))
    assert vals==[(3,1,0),(15,6,1)]
    prior,after=(sum(w*F(v-drop*f,t) for w,(t,v,f) in zip((24,15),vals))
                 for drop in (0,1))
    assert (prior,after)==(14,13)
    print('Short sides 4,5 (total, avoid internal units, force a short mark)',vals)


if __name__=='__main__':
    for N in (5,7,9):
        compare(N)
    ncases=sum(barriers(c,m) for c in range(1,6) for m in range(6) if c+m>=2)
    print('Every witness in',ncases,'colour strings checked for c=1..5, m=0..5, N>=5.')
    recurrence()
    limits()
    tails()
    print('[OK] Stack coefficients and multiplicities.')
