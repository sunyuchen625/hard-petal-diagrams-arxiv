"""Exact checks with separate indeterminates for U, V, outer L and cover."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit('Assertions required.')
tools=run_path(str(Path(__file__).with_name('audit.py')))


def leading(tables):
    # Leading three coefficients of the numerator by Lagrange's formula.
    coeffs=defaultdict(F)
    coeffs[0,0,0,0,0,0]=F(1)
    for key in sorted(set(a for n in range(17,44,2) for a in tables[n])):
        k,r,l,w=key
        j=k-r-l
        m=2*k+2*l-r
        degree=m-l
        grid=tuple(range(17,17+2*(degree+1),2))
        numerator=Counter()
        for n in grid:
            y=tables[n].get(key,F(0))*tools['fall'](n-1,m)
            b=Counter({0:y})
            for other in grid:
                if other!=n:
                    c=Counter()
                    for i,v in b.items():
                        c[i+1]+=v/F(n-other)
                        c[i]-=v*other/F(n-other)
                    b=c
            numerator.update(b)
        for n in range(grid[-1]+2,44,2):
            assert sum(n**i*a for i,a in numerator.items())==tables[n].get(key,0)*tools['fall'](n-1,m)
        for d in range(3):
            coeffs[d,k,r,j,l,w]=numerator[m-d]+sum(
                i*coeffs[d-1,k,r,j,l,w] for i in range(1,m+1) if d>0)
            if d==2:
                coeffs[d,k,r,j,l,w]-=sum(i*h for i in range(1,m+1)
                    for h in range(i+1,m+1))*coeffs[0,k,r,j,l,w]
    return {key:v for key,v in coeffs.items() if v}


def formula(x,y,z,w):
    t=w-1
    s,v=-x,y*t
    f=2*s+2*v-2*s*s-v*v/2
    g=(2*s+4*v-2*s*s+4*s*v-v*v-2*s**3-7*s*s*v-7*s*v*v/2-v**3/4
       +2*s**4+s*s*v*v+v**4/8)
    delta=-w*t
    k=f+y*y*delta/2
    j=z*t*(1+v)
    r=(g+y*y*delta*(2+x+f/2)+y**3*w*w*t/4+y**4*delta**2/8
       +j*(6+k-v)+z*y*delta*(3+4*v)+j*j/2)
    return (F(1),k+j,r)


def compare(tables):
    # Multiply the raw series by exp(2x-yt) through degree 4 in x,y,z.
    # Every individual degree, also in w, is at most four. Equality on a
    # five-point Cartesian grid therefore implies polynomial equality.
    data=leading(tables)
    for (d,k,r,j,l,w),a in data.items():
        assert r+j+l==k<=4 and w<=k and l<=d
    for x,y,z,w in product(map(F,range(-2,3)),repeat=4):
        value=Counter()
        for (d,k,r,j,l,b),a in data.items():
            value[d,k]+=a*x**r*y**j*z**l*w**b
        expected=formula(x,y,z,w)
        for d in range(3):
            out=[]
            for k in range(5):
                out.append(sum(value[d,k-i]*(2*x-y*(w-1))**i/factorial(i)
                               for i in range(k+1)))
            assert sum(out)==expected[d],(x,y,z,w,d,sum(out),expected[d])
            assert not any(out[2*d+1:])
    print('625 exact grid points with U, V, L and cover all separate.')


def optimum():
    # Coefficients in t of the conditional law and the Poisson series.
    law=(F(0),F(5,4),F(25,8),F(-1))
    linear=F(5,2)
    zero=sum((-1)**k*a for k,a in enumerate(law))
    adjustment=linear**2/2-zero
    assert zero==F(23,8) and adjustment==F(1,4)
    proxy=(F(0),adjustment,linear**2/2,F(0))
    assert tuple(a-b for a,b in zip(law,proxy))==(0,1,0,-1)
    # t-t^3 = -2w + 3w^2 - w^3. Compare both cubics, then check far signs by hand.
    positive=F(0)
    for k in range(100):
        a=(-2*k+3*k*(k-1)-k*(k-1)*(k-2))
        assert a==k*(2-(k-3)**2)
        assert (a>0)==(2<=k<=4) and (a==0)==(k==0)
        positive+=F(max(0,a),factorial(k))
    assert positive==F(13,6) and F(5-1,factorial(5))==F(1,30)
    print('Zero-matching parameter coefficients:',1,linear,adjustment)
    print('Scaled positive mass:',positive,'at 2, 3, 4.')


if __name__=='__main__':
    compare(tools['slots'](sys.argv[1]))
    optimum()
    print('[OK] Split corrections and Poisson comparison.')
