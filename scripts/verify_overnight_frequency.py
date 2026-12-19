"""Independent checks of the switch bound and the two levels of obstruction.

The cyclic census below uses the literal matching rule at every height cut.
It has no bit mask, path search or exchange procedure in common with census.cpp.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit('Please enable assertions.')
rules = run_path(str(Path(__file__).with_name('verify_overnight_manuscript.py')))
cut, exchanges, edges = (rules[k] for k in ('cut','exchanges','edges'))
by_runs = run_path(str(Path(__file__).with_name('verify_overnight_chords.py')))['by_runs']
expected = {
    # A, A intersect B, rigid, no decrease under cap N, no isolated chord,
    # no unit or midpoint event, number of short witnesses on A (with multiplicity)
    5:(2,0,2,2,2,2,0),
    7:(46,0,46,46,16,16,0),
    9:(3106,576,2530,2710,964,964,720),
    11:(315862,45232,270630,284336,89920,94760,50424),
    13:(45132474,5748418,39384056,41876858,12942342,13810976,5606640)
}


def gaps(p):
    return sum(abs(a-b) in (1,len(p)-1) for a,b in edges(p))


def force(p):
    if p[-1]==1:
        return (0,) + p[:0:-1]
    j = p.index(1)
    return (0,1)+p[j-1:0:-1]+p[j+1:]


def neighbours(p):
    n = len(p)
    for r in range(n):
        q = tuple((a+r)%n for a in p)
        for _,u,w in exchanges(q):
            swap = {u:u+1,u+1:u,w:w+1,w+1:w}
            yield cut(tuple((swap.get(a,a)-r)%n for a in q))


def matches(p, h, pair):
    q = cut(p,h)
    for j in range(1,len(p),2):
        if pair=={q[j],q[j+1]}:
            return True
    return False


def check(n):
    dist, image, conditional = Counter(), Counter(), Counter()
    graph = {}
    witnesses, positives,negatives = 0,0,0
    obs = Counter()
    for tail in permutations(range(1,n)):
        p=(0,)+tail
        x=gaps(p)
        q=force(p)
        assert q[:2]==(0,1)
        image[q]+=1
        y=gaps(q)
        dist[x]+=1
        conditional[y]+=1
        d=x+1-y
        if tail[0]==1 or tail[-1]==1:
            assert d==1
        else:
            a,b=p[1],p[p.index(1)+1]
            assert d==(a==n-1)+(b==2)-(abs(a-b)==1)
        positives+=max(0,d)
        negatives+=max(0,-d)
        if x: continue
        graph[p]=set(neighbours(p))
        no_v=True
        for h in range(n):
            inner=matches(p,h,{(h-1)%n,(h+1)%n})
            no_v &= not inner
            if inner and matches(p,h,{(h-2)%n,(h+2)%n}):
                witnesses+=1
                assert graph[p]
        obs['noV'] += no_v
        if not list(by_runs(p)):
            assert no_v and not graph[p]
            obs['C']+=1
    assert len(image)==factorial(n-2) and set(image.values())=={n-1}
    assert all(conditional[x]*2*n==dist[x]*x*(n-1) for x in range(n+1))
    assert F(positives,factorial(n-1))<=F(4*n-10,(n-1)*(n-2))
    assert F(negatives,factorial(n-1))<=F(2*(n-3),(n-1)*(n-2))
    # Backwards flood from every exit. Stop at the first deletion.
    reverse=defaultdict(set)
    done=set()
    for p,row in graph.items():
        for q in row:
            if q in graph:
                reverse[q].add(p)
                assert p in graph[q]
            else:
                assert gaps(q)
                done.add(p)
    pending=list(done)
    while pending:
        q=pending.pop()
        for p in reverse[q]-done:
            done.add(p)
            pending.append(p)
    a=len(graph)
    x=sum(bool(steps) for steps in graph.values())
    data=a,x,a-x,a-len(done),obs['C'],obs['noV'],witnesses
    assert data==expected[n],(n,data)
    print(n,'conditional fibres',len(image),'preimages',n-1,'A, AB, R, D, C, noV, E',data)


def bounded(n):
    # Marked edges on the height circle. Each proper k-edge set with j runs
    # has 2**j choices of orientation, then contracts to a cycle on n-k items.
    total=2*(-1)**n+factorial(n-1)
    for k in range(1,n):
        ways=0
        for j in range(1,min(k,n-k)+1):
            a,b=divmod(n*comb(k-1,j-1)*comb(n-k-1,j-1),j)
            assert b==0
            ways+=(1<<j)*a
        total+=(-1)**k*ways*factorial(n-k-1)
    return total


def pair_avoidance(r):
    """Avoid a whole path of forbidden edges in a uniform perfect matching."""
    def moment(j):
        if 2*j>r:
            return F(0)
        return F(comb(r-j,j),prod(r-2*i+1 for i in range(1,j+1)))
    assert moment(1)==1
    partial=sum((-1)**j*moment(j) for j in range(5))
    assert partial==F(1,3)+F((r-4)*(r-6),24*(r-1)*(r-3))<F(3,8)
    if r<=80:
        exact=sum((-1)**j*moment(j) for j in range(r//2+1))
        assert 0<exact<=partial
        if r<=12:
            def count(free):
                if not free:
                    return 1
                return sum(count(free[1:i]+free[i+1:]) for i in range(1,len(free))
                           if free[i]>free[0]+1)
            assert exact==F(count(tuple(range(r))),prod(range(1,r,2)))


def rational():
    # Adjacent even and odd partial sums bracket exp(-2).
    hi=sum(F((-2)**k,factorial(k)) for k in range(61))
    lo=hi-F(2**61,factorial(61))
    assert 0 < lo < hi < F(1,7)
    for n in range(9,10004,2):
        pair_avoidance(n-5)
        d=F(4*n-10,(n-1)*(n-2))
        coeff=1-F(6,7)*F(n-1,2*n)
        budget=coeff*d+F(2,7*(n-1))
        assert budget==F(18*n*n-32*n-30,7*n*(n-1)*(n-2))<F(3,n)
        assert coeff==F(4*n+3,7*n)
        assert F(2*(n-3),(n-1)*(n-2)) < F(2,n)
        assert 3*coeff+F(2*n,7*(n-1))<=F(61,28)<F(9,4)
        if n>=23:
            assert F(n*(n+2),(n-2)*(n-4)*(n-6))<=F(2,n)
        else:
            assert hi<F(3,n)<F(5,n)
    for n in [5,7,*range(9,104,2),201,301,501]:
        exact=bounded(n)
        if n in expected:
            assert exact==expected[n][0]
            if n>=9:
                loss=F(expected[n][1],factorial(n-1))
                assert loss<=F(3*n*(n+2),8*(n-2)*(n-4)*(n-6))
                assert hi-F(3,n)<F(expected[n][2],factorial(n-1))<lo+F(3,n)
        p=F(exact,factorial(n-1))
        assert hi-F(3,n)<hi-F(9,4*n)<p<lo+F(9,4*n)<lo+F(3,n)
        if n in (9,11,13,21,51,101,201,301,501):
            print(n,'P(A)',float(p),'N(P(A)/exp(-2)-1)',float(n*(p/hi-1)))


if __name__=='__main__':
    for n in (5,7,9):
        check(n)
    rational()
    print('[OK] Switch law, exchange components, inclusion-exclusion and finite constants.')
