"""Independent exact series test for the single-mark calculation in report 02.

The principal parts in z are expanded directly as rational power series in t.
The comparison calculation uses the common denominator in X and z. The two
algorithms share only factorial weights and the definition of the count.
"""
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial, prod
from runpy import run_path

if not __debug__:
    raise SystemExit('Assertions required.')
M = 60
one = [F(not i) for i in range(M+1)]


def plus(*items):
    return [sum(row) for row in zip(*items, strict=True)]


def scale(c, p):
    return [c*y for y in p]


def mul(p,q):
    return [sum(p[i]*q[k-i] for i in range(k+1)) for k in range(M+1)]


def inverse(p):
    q = [1/p[0]]
    for i in range(1, M+1):
        q.append(-q[0]*sum(p[j]*q[i-j] for j in range(1,i+1)))
    assert mul(p,q)==one
    return q


a = [F(1)]*(M+1)
b = [F((-1)**i) for i in range(M+1)]
V = [F(1)] + [F(2)]*M
w = inverse(mul(V,V))
g = inverse(plus(one,w))
h = mul(mul(g,g),w)
A = mul(a,a)
K = plus(A,scale(2,mul(a,b)))
B = plus(mul(K,g),scale(-2,A),scale(-1,a))
C = plus(mul(K,h),mul(plus(scale(2,mul(mul(a,b),g)),scale(-1,a)),plus(g,scale(-2,one))),
         mul(mul(b,b),mul(g,g)),scale(-1,mul(b,g)))
assert A[0]==1 and A[1]==2 and B[0]==F(-3,2)
counts = [0]*(M+1)
power = one
for q in range(M+1):
    principal = plus(scale(comb(q+2,2),A), scale(q+1,B), C)
    for d in range(q%2, M+1-q, 2):
        coeff = 2*sum(principal[i]*power[d-i] for i in range(d+1))
        assert coeff>=0 and coeff.denominator==1
        counts[q+d] += (-1)**d*factorial(q)*coeff.numerator
    power = mul(power,V)
other = run_path('scripts/verify_overnight_marked.py')
assert list(other['marked'](M+5))==[(m+5,counts[m]) for m in range(0,M+1,2)]
print('Two-pole coefficient extraction agrees at all odd N=5..65.')
print('Single-mark counts at N=5,7,9,11,13,15,17', counts[:13:2])

# Directly enumerate cyclic orders rooted at the prescribed midpoint.
triggers = ((0,2),(4,2),(1,8),(3,5))
stat = [0]*6
for rest in permutations((0,1,3,4,5,6,7,8)):
    p = (2,*rest)
    edges = {frozenset((p[i-1],p[i])) for i in range(9)}
    if any(frozenset((x,(x+1)%9)) in edges for x in p):
        continue
    pairs = {frozenset(rest[i:i+2]) for i in range(0,8,2)}
    if {frozenset((0,4)),frozenset((1,3))} <= pairs:
        hit = [frozenset(e) in edges for e in triggers]
        stat = [x+y for x,y in zip(stat,[1,*hit,any(hit)],strict=True)]
assert stat==[80,28,28,16,16,60] and counts[4]==stat[0]
print('N=9. Rooted E0 with A, four triggers, union:',stat)

for n in range(11,502,2):
    k = (n-3)//2
    weights = [comb(k+1,3)+comb(k,2)+k-1, comb(k,3)+(k-2)*(k-1), comb(k-1,3)]
    s = sum(x*(k-i)*(k-i-1) for i,x in enumerate(weights,2))
    assert 6*s==(3*k*k-3*k+2)*(k-1)*(k-2)*(k-3)
    p = F(64*s,prod(range(n-9,n)))
    r = F(1,n)
    assert p*n**4 == (1+4*r/(1-8*r)+5*r*r/(3*(1-4*r)*(1-8*r))) / prod(1-i*r for i in [1,2,3,6])
    v = n*(n**4*p-1)
    if n>11:
        assert 16<v<prev
    if n==15:
        assert v==F(326145,7007)<47
        print('N=15. Scaled two-mark error',v)
    prev = v
print('[OK] Weighted slots, second expression, decreasing error, N=11..501 odd.')
