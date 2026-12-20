"""Exact polynomial certificates for the independent finite-bounds note.

Run with python3 -I from the repository root. Requires SymPy.
No numerical root or series fitting is used.
"""
import sympy as s

if not __debug__:
    raise SystemExit('Assertions required.')

n,u,z,x,j,d,p,q=s.symbols('n u z x j d p q')
Z=s.Integer(0)


def same(a,b=Z):
    assert s.cancel(a-b)==0,(a,b)


def positive(f,t,lower):
    assert all(c>=0 for c in s.Poly(f.subs(t,x+lower),x).all_coeffs())
    assert f.subs(t,lower)>0


def falling(t,k):
    return s.prod(t-i for i in range(k))


def generating():
    D=z**2*(1-z)**2*(1+z)*(1-2*z-z**2)
    P=1-3*z-4*z**2+8*z**3+3*z**4+3*z**5
    w=z*(1-z)/(1+z)
    g=s.cancel(z*w.diff(z)/w)
    h=-2*z/(1+z)
    same(P,D*(g.diff(z)/g+w.diff(z)/w**2))
    R=D*(h.diff(z)-g*w.diff(z)/w)-P*h
    same(R,z**6+13*z**5+2*z**4+2*z**3-11*z**2+9*z-8+8/(z+1))
    left0=[P.coeff(z,i)-D.expand().coeff(z,i+1)*(n-i) for i in range(7)]
    L=lambda t:[1,-t-2,3*t-10,8,19-4*t,t-2,t-6]
    assert list(map(s.expand,left0))==L(n)
    A=lambda t:t*t-7*t+9
    C=lambda t:t*t-5*t+3
    Q=lambda t:[A(t),-t**3+8*t**2-18*t+21,-4*t*(t-5),2*(t-6)*C(t),-A(t),-(t-5)*C(t)]
    # Poulet (1919), p. 120, eq. (6), for index i>5.
    # The variable list in decreasing subscript starts at gamma_(i+2)^0.
    i=n-2
    original=[i*i-3*i-1,-(i**3-2*i*i-2*i-9),-4*(i-3)*(i+2),
              2*(i-4)*(i*i-i-3),-(i*i-3*i-1),-(i-3)*(i*i-i-3)]
    assert len(original)==len(Q(n))==6
    for old,new in zip(original,Q(n)):
        same(old,new)
    print('Poulet equation (6) maps to Q_n at i=n-2, hence n>=8.')
    def poly(lst):
        return sum(z**i*v for i,v in enumerate(lst))
    same(A(n)*A(n-1)*(poly(L(n))+z*poly(L(n-1))),
         A(n-1)*poly(Q(n))-2*(n-3)*(n-5)*z*poly(Q(n-1))-A(n)*z*z*poly(Q(n-2)))
    print('Formal differential equation, six lags and five lags verified.')
    W=A(n)*falling(n-1,4)
    B=[2*(n-6)*falling(n-2,3),4*n*(n-5)*(n-3)*(n-4),-2*(n-6)*C(n)*(n-4),A(n),C(n)]
    for i,b in enumerate(B,1):
        same(b+W*int(i==1),-W*Q(n)[i]/(A(n)*falling(n-1,i)))
    V=n*(n-5)*(n-3)*(n-4)+2*n*n-18*n+39
    same(sum(B),4*V)
    same(B[1]+B[2],2*(n-4)*((n-5)*(n*n-3)+3))
    t=n-6
    same(W-n*(n-5)*(V+2*C(n)),3*(t**4+10*t**3+32*t**2+37*t+6))
    positive(B[1]+B[2],n,11)
    positive(W-n*(n-5)*(V+2*C(n)),n,11)
    print('Positive polynomial identities for both monotonicities verified.')
    return W,B,L(n)


def truncate(t,k=7):
    """All operations are in Q[x]/(x^k)."""
    return s.Poly(t,x).rem(s.Poly(x**k,x)).as_expr()


def asymptotics(W,B,L):
    def reverse(poly,k):
        return s.cancel(x**k*poly.subs(n,1/x))
    H=reverse(W,6)
    b=[reverse(i,4) for i in B]
    def term(lag,power):
        if power==0:
            return s.Integer(1)
        return sum(s.binomial(power+j-1,j)*lag**j*x**(power+j) for j in range(7-power))
    def T(k):
        return truncate(H*(x**k-term(1,k))-x*x*sum(m*term(i,k) for i,m in enumerate(b,1)))
    # Independently substitute in the inhomogeneous recurrence. Its right
    # hand side divided by (n-1)! is smaller than any inverse power.
    c=[]
    for i,f in enumerate(map(s.sympify,L)):
        v=reverse(f,i)
        for a in range(1,i+1):
            v=truncate(v*sum((a*x)**j for j in range(7)))
        c.append(v)
    def S(k):
        return truncate(sum(v*term(i,k) for i,v in enumerate(c)))
    for fun,expected in ((T,(20,-196,648)),(S,(20,84,164))):
        cols=[fun(k) for k in range(6)]
        same(cols[0]-4*cols[1],sum(u*x**j for j,u in enumerate(expected,4)))
        coeff=[1]
        res=cols[0]
        for k in range(1,6):
            same(truncate(cols[k],k+2),-k*x**(k+1))
            coeff.append(res.coeff(x,k+1)/k)
            res=s.expand(res+coeff[k]*cols[k])
        same(res)
        assert coeff==[1,-4,0,s.Rational(20,3),s.Rational(58,3),s.Rational(796,15)]
        same(res-4*cols[5],20*x**6)
        print(fun.__name__,coeff,'residual for 736/15:',res-4*cols[5])


def match():
    def avoid(weight):
        return sum((-1)**i*falling(p-i,i)*weight(i) /
                   (s.factorial(i)*s.prod(p+1-2*k for k in range(1,i+1))) for i in range(5))
    F=s.Rational(1,3)+(p-4)*(p-6)/(24*(p-1)*(p-3))
    G=s.Rational(1,3)+p*(p+2)/(24*(p*p-1))
    same(avoid(lambda k:1),F)
    same(avoid(lambda k:1-k/(p+1)),G)
    same(3-1/p-8*F,(p*p-3*p-3)/(p*(p-1)*(p-3)))
    same(3+1/p-8*G,(p*p-p-3)/(3*p*(p*p-1)))
    positive(p*p-3*p-3,p,4)
    positive(p*p-p-3,p,4)
    mix=(q+1)*(3-1/p)*(3+1/q)+(p+1)*(3-1/q)*(3+1/p)
    same(mix,9*(p+q+2)-(3*(q-p)**2+(p+q+2))/(p*q))
    # More precise alternative using an equal absolute saving on each layer.
    same(3-5/(3*(p+1))-8*F,(p-4)*(p+9)/(3*(p+1)*(p-1)*(p-3)))
    same(3+1/(p+1)-8*G,(p-4)/(3*(p*p-1)))
    R=p+1
    S=q+1
    sharp=S*(3-5/(3*R))*(3+1/S)+R*(3-5/(3*S))*(3+1/R)
    same(sharp,9*(R+S)-4-5*(R-S)**2/(R*S)-s.Rational(5,3)*(1/R+1/S))
    m=s.symbols('m')
    f2=3/((2*m-1)*(2*m-3))
    f3=f2*5/(2*m-5)
    same(8/((2*m-1)*(2*m+2))-f2-(m-4)*f3/2,
         5*(m-6)*(m-7)/((2*m-1)*(2*m-3)*(2*m-5)*(2*m+2)))
    term=(s.Rational(9,64)*(n-3)-s.Rational(1,16))*8/((n-6)*(n-3))
    same((3*n-11)/(8*(n-6))-F.subs(p,n-5)-term,
         (3*n-29)/(8*(n-6)*(n-8)*(n-3)))
    print('Complete and punctured intervals, paired weights and residual verified.')


def gaps():
    r=u+6
    h=u+3
    v=u-3+d
    z=u-6+2*d
    binom=lambda a,k:falling(a,k)/s.factorial(k)
    sums=[1,h,binom(h,2)-u/2,binom(h,3)-u*(h-2)/2+v/4,
          binom(h,4)-u*binom(h-2,2)/2+(v*(h-4)+binom(u,2))/4-z/8]
    f=0
    for k,t in enumerate(sums):
        f+=(-2)**k*t*falling(r-k,4-k)
    high=u**4+6*u**3+89*u**2+204*u+402
    same(3*f,high+6*(u-7)*(d-2))
    gap=4*u**3+10*u**2+46*u-14
    same(falling(r,4)-high,3*gap)
    same(5*gap-8*r*(r-2)*(r-3),12*u**3-54*u**2-202*u-646)
    positive(5*gap-8*r*(r-2)*(r-3),u,8)
    same((r+1)*(r+2)*(r+3)*(r+4),(r*r+5*r+4)*(r*r+5*r+6))
    W=n*n/((n-2)*(n-4))
    same(W.diff(n),-2*n*(3*n-8)/((n-2)*(n-4))**2)
    assert 9*W.subs(n,19)/8<s.Rational(8,5)
    assert W.subs(n,65)*(s.Rational(1,7)+s.Rational(73,8*59))<s.Rational(1,3)
    print('Fourth-order path count, derivative and transition inequalities verified.')


if __name__=='__main__':
    asymptotics(*generating())
    match()
    gaps()
    print('[OK] Exact identities in the finite-bounds note.')
