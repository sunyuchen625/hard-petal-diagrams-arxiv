"""Count anchored short exchanges by filling the free positions; exact and conditional checks."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial, exp, sqrt
from random import Random
from runpy import run_path

witnesses = run_path('scripts/verify_overnight_petaluma.py')['witnesses']


def tables(n):
    """E_0 fixes the base height 2 and two slots filled by 0,4 and 1,3."""
    for i, j in permutations(range(1, n, 2), 2):
        for l, r in product((0,1),repeat=2):
            q = [2]+[-1]*(n-1)
            q[i:i+2] = (4*l, 4-4*l)
            q[j:j+2] = (1+2*r, 3-2*r)
            yield q


def complete(q):
    n = len(q)
    def allowed(x, y):
        return abs(y-x) not in (1,n-1)

    @lru_cache(None)
    def visit(i, prev, mask):
        if i == n:
            return int(allowed(prev, q[0]))
        if q[i] != -1:
            return visit(i+1,q[i],mask) if allowed(prev,q[i]) else 0
        return sum(visit(i+1,h,mask^(1<<h)) for h in range(5,n) if mask & (1<<h) and allowed(prev,h))

    result = visit(1,2,(1<<n)-(1<<5))
    visit.cache_clear()
    return result


def conditioned(n):
    rows = list(tables(n))
    assert len(rows) == (n-1)*(n-3)
    count = len(rows)*factorial(n-5)
    assert count*(n-2)*(n-4) == factorial(n-1)
    good = sum(complete(q) for q in rows)
    print(n, 'A & E_0',good,'of',count, 'Pr(A|E_0)', round(good/count,7))
    return good


def exhaustive(n):
    by_size = Counter()
    seam = covered = overlap = missing = 0
    for tail in permutations(range(1,n)):
        p=(0,)+tail
        pairs = tuple(zip(p,p[1:]+p[:1]))
        if any(abs(x-y)==1 for x,y in pairs):
            continue
        hits = list(witnesses(p))
        direct = any(x != n-1 and (x+a+2)%n != n-1 for x,a,mask in hits)
        if abs(tail[0])==n-1 or tail[-1]==n-1:
            seam += 1
            covered += direct
            continue
        starts = [x for x,a,mask in hits if a == 1]
        assert all((x+1)%n in starts for x,a,mask in hits if a==3)
        by_size[len(starts),any(a>=4 for x,a,mask in hits)] += 1
        missing += bool(hits) and not direct
        overlap += 0 in starts
    loss = sum(by_size.values()) - by_size[0,False]
    total = sum(by_size.values())
    assert n*overlap == sum(i*c for (i,k),c in by_size.items())
    assert n*missing <= 2*loss
    assert loss*(n-2)*(n-4)*(n-6) <= factorial(n-1)*n*(n+2)
    print(n, 'A / loss / R / R0',total,loss,total-loss,total-loss+missing+seam-covered,
          'only seam',seam,'seam X',covered,'missed',missing,'(short multiplicity, long)',sorted(by_size.items()))
    return overlap


for n in (7,9,11):
    assert conditioned(n) == exhaustive(n)
for n in (13,15):
    conditioned(n)

rng = Random(648517)
samples = 50000
for n in (31,101,501,1001):
    good = 0
    for _ in range(samples):
        i, j = rng.sample(range(1,n,2),2)
        a, b = rng.randrange(2), rng.randrange(2)
        rest = list(range(5,n))
        rng.shuffle(rest)
        rest.insert(0,2)
        for k,pair in sorted(((i,(4*a,4-4*a)),(j,(1+2*b,3-2*b))), reverse=False):
            rest[k:k] = pair
        assert rest[i] in (0,4) and rest[j] in (1,3) and len(rest)==n
        good += all(abs(rest[k]-rest[k-1]) not in (1,n-1) for k in range(n))
    p = good/samples
    print(n,'conditional E_0 trials', samples, 'P(A|E_0)', p, 'SE',round(sqrt(p*(1-p)/samples),6),
          'limit',round(exp(-2),7))
