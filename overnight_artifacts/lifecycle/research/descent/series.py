"""Principal parts for a short mark and independent circular moments."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from runpy import run_path
import sympy as s
if not __debug__:
    raise SystemExit('Assertions required.')
here=Path(__file__).resolve().parent
x,z,t,d,q=s.symbols('x z t d q')


def expectation(f):
    # The signed exponential sum divided by exp(-2), evaluated two ways.
    poly=s.Poly(f,d)
    r=poly.degree()
    values=[poly.eval(i) for i in range(r+1)]
    a=s.Integer(0)
    for i in range(r+1):
        a+=(-2)**i*values[0]/s.factorial(i)
        values=[y-x for x,y in zip(values,values[1:])]
    b=s.Integer(0)
    term=s.Integer(1)
    for i in range(r+1):
        b+=poly.nth(i)*term.subs(x,-2)
        term=s.expand(x*(s.diff(term,x)+term))
    assert a==b
    return a


def single():
    a,b=1/(1-t),1/(1+t)
    v=(1+t)/(1-t)
    U=1/(1-z*t*v)
    V=1/(1+z*t/v)
    H=(a*U+b*V)/2
    J=(U+V)/2
    denom=1-(1+4*z+z**2)*t**2+z**2*t**4
    assert s.cancel(H-(1-z*t**2)/denom)==0
    assert s.cancel(J-(1-(1+2*z)*t**2)/denom)==0
    G=4*H*(2*H-1)*(J-1)
    pole=s.factor(x**3*G.subs(z,(1-x)/(t*v)))
    A,B,C=[s.factor(s.diff(pole,x,i).subs(x,0)/s.factorial(i)) for i in range(3)]
    part=A*U**3+B*U**2+C*U
    assert s.cancel(s.factor(G)-s.factor(part)-s.factor(part.subs(t,-t)))==0
    assert (s.cancel(A-a*a),B.subs(t,0),B.diff(t).subs(t,0),C.subs(t,0))==(
        0,-s.Rational(3,2),-1,s.Rational(1,2))
    P=A+(3*A+2*B)*x+(2*A+2*B+2*C)*x*x
    data=s.series(P.subs(t,t*x),x,0,3).removeO().expand()
    print('Expansion by total degree',data,flush=True)
    assert s.expand(data-1-2*x*t-(3*t**2+4*t)*x**2)==0
    # Extract [t^d] against exp(2qt), expand in x=1/M, q=M-d.
    p2=3*s.ff(d,2)/4+2*d+s.ff(d,3)/12
    normalized=1+d*x+(d*d+p2)*x*x
    # q^(d+2) q! / (M^2 M!), first two logarithmic terms.
    L1=-d*(d+2)+d*(d-1)/2
    L2=-(d+2)*d*d/2+d*(d-1)*(2*d-1)/12
    multipl=s.expand(normalized*(1+L1*x+(L2+L1*L1/2)*x*x))
    b1,b2=[multipl.coeff(x,j) for j in (1,2)]
    assert s.expand(2*b1+d**2+3*d)==0
    assert s.expand(8*b2-(d**4+4*d**3+7*d*d+12*d))==0
    assert expectation(b1)==2 and expectation(b2)==-1
    correction=1+expectation(b1)*x+expectation(b2)*x*x
    pref=(1+5*x)**2/s.prod(1+i*x for i in range(1,5))
    joint=s.series((pref*correction).subs(x,x/(1-5*x)),x,0,3).removeO()
    cond=s.series(joint*(1-2*x)*(1-4*x),x,0,3).removeO()
    assert joint==1+2*x-x*x and cond==1-4*x-5*x*x
    print('Single after normalization',b1,b2,'joint',joint,'given E',cond)


def circular():
    # Choose d height edges, expand 2^(-number of consecutive selected pairs).
    # For every j count the possible numbers of components of marked joins.
    def numerator(j):
        return sum(s.binomial(j-1,r-1)*s.ff(d,j+r)/s.factorial(r)
                   for r in range(1,j+1))
    joins=1+sum((-x/2)**j*numerator(j)/s.prod(1-i*x for i in range(1,j+1))
                for j in range(1,4))
    result=s.series(joins/(1-d*x),x,0,4).removeO().expand()
    coefs=[expectation(result.coeff(x,j)) for j in range(4)]
    assert coefs==[1,-4,0,s.Rational(20,3)]
    print('Circular coefficients',coefs)


def direct():
    # Exact integer count, with rational enclosures for exp(2).
    values=run_path('scripts/verify_overnight_marked.py')
    den=sum(F(2**j,factorial(j)) for j in range(45))
    lo=den
    hi=den+F(2**45,factorial(45))*F(23,22)
    for n,w in values['marked'](1001):
        if n not in {51,101,201,501,1001}:continue
        marked=F(n*w,factorial(n-1))
        residual=lambda e:n**3*(e*marked-F(1,n)-F(2,n*n))
        lower,upper=residual(lo),residual(hi)
        assert 0<upper-lower<F(1,10**25)
        print('N',n,'scaled remainder (rounded)',float(lower))
        if n==1001:assert -F(11,10)<lower<upper<-F(9,10)


if __name__=='__main__':
    single()
    circular()
    direct()
    print('[OK] Principal parts, falling-factorial and integer checks.')
