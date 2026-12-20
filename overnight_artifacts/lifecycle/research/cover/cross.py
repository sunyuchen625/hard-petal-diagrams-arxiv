"""Reconstruct the coefficients via slot DP and exact finite differences.

This independent route knows only that (N-1)_(r+2j) clears each denominator
and gives a polynomial of degree at most r+2j for N>12. The last sizes
are held out. No floating point fitting is used.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import permutations
from math import factorial, comb, prod
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise SystemExit('Assertions required.')


def falling(n,h):
    return prod(n-i for i in range(h))


def read_rows(file):
    table=defaultdict(lambda:defaultdict(F))
    seen=set()
    for line in Path(file).read_text().splitlines():
        n,r,j,s,ways=map(int,line.split())
        assert 1<=r+j<=4 and 1<=s<=n and ways>=0
        assert (n,r,j,s) not in seen
        seen.add((n,r,j,s))
        # Unordered choices, ordered height roles, first position fixed.
        table[n][r,j]+=F(factorial(r)*factorial(j)*ways,falling(n-1,s-1)*2**r)
    assert set(table)==set(range(5,32,2))
    for n in sorted(table):
        table[n][0,0]=F(1)
        assert len(table[n])==15
    return table


def direct(n):
    # Detect matched neighbors by starting after each midpoint. No
    # relative odd-distance test and no symmetry except the first 0.
    hist=Counter()
    for tail in permutations(range(1,n)):
        word=(0,)+tail
        x=sum((a-b)%n in (1,n-1) for a,b in zip(word,tail+(0,)))
        y=0
        for i,m in enumerate(word):
            rest=word[i+1:]+word[:i]
            pair={(m-1)%n,(m+1)%n}
            y+=any({a,b}==pair for a,b in zip(rest[::2],rest[1::2]))
        hist[x,y]+=1
    return {(r,j):F(sum(falling(x,r)*falling(y,j)*c for (x,y),c in hist.items()),
                    2**r*factorial(n-1)) for r in range(5) for j in range(5-r)}


def interpolate(values,degree):
    # Newton forward coefficients in the basis binom((n-13)/2,k).
    result=[F(0)]*(degree+1)
    basis=[F(1)]
    for i in range(degree+1):
        for d,a in enumerate(basis):
            result[d]+=values[0]*a
        values=[b-a for a,b in zip(values,values[1:])]
        new=[F(0)]*(i+2)
        for d,a in enumerate(basis):
            new[d]-=a*F(13+2*i,2*i+2)
            new[d+1]+=a*F(1,2*i+2)
        basis=new
    assert values and not any(values)
    return result


def reconstruct(table):
    out={}
    for r,j in sorted(table[13],key=lambda k:(sum(k),k)):
        m=r+2*j
        ns=range(13,32,2)
        seq=[falling(n-1,m)*table[n][r,j] for n in ns]
        coefs=interpolate(seq,m)
        assert all(sum(c*n**i for i,c in enumerate(coefs))==v for n,v in zip(ns,seq))
        x=(coefs[::-1]+[F(0),F(0)])[:3]
        h=m*(m+1)//2
        g=sum(i*j for i in range(1,m+1) for j in range(i+1,m+1))
        a=x[0]
        b=x[1]+a*h
        c=x[2]+b*h-a*g
        assert a==1 and b==r+2*j-comb(r,2)-comb(j,2)
        out[r,j]=[a,b,c]
        print('r j',r,j,'numerator in ascending powers',*[str(t) for t in coefs])
    return out


def zero(table):
    # At s=t=-1 binomial inversion in total degree suffices.
    # Sum X and Y before inversion. The resulting intensity is three.
    for d,answer in enumerate((F(1),-F(13,2),F(87,8))):
        vals=[sum(comb(k,r)*2**r*table[r,k-r][d] for r in range(k+1))/3**k for k in range(5)]
        result=F(0)
        for i in range(5):
            if i>2*d:
                assert vals[0]==0
            result+=F((-3)**i,factorial(i))*vals[0]
            vals=[b-a for a,b in zip(vals,vals[1:])]
        assert result==answer
        print('coefficient of N^(-%d) for no short edges, scaled by exp(3)'%d,result)


def main(file):
    table=read_rows(file)
    for n in (5,7,9):
        assert table[n]==direct(n)
    print('Direct cyclic enumeration agrees at 5,7,9.')
    c=reconstruct(table)
    zero(c)
    py=runpy.run_path(str(Path(__file__).with_name('moments.py')))
    data=py['build']()
    for n in range(13,32,2):
        w=py['evaluate'](data,n)
        assert w==table[n],(n,[(k,v,table[n][k]) for k,v in w.items() if v!=table[n][k]])
    test=py['coeffs'](data)
    assert test==c
    print('All 150 rational moments agree, including values held out of interpolation.')
    a,b,d=py['newton'](test)
    assert a=={(0,0):1}
    assert b=={(1,0):2,(0,1):2,(2,0):-2,(0,2):-F(1,2)}
    assert d=={(1,0):2,(0,1):4,(2,0):-2,(1,1):4,(0,2):-1,
               (3,0):-2,(2,1):-7,(1,2):-F(7,2),(0,3):-F(1,4),
               (4,0):2,(2,2):1,(0,4):F(1,8)}
    assert sum((-1)**r*w for (r,j),w in d.items() if not j)==0
    print('[OK] Full second-order polynomial and circular marginal.')


if __name__=='__main__':
    main(sys.argv[1])
