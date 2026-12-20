"""Check the compressed result against the complete list of ordinary cuts."""
from collections import defaultdict
from itertools import permutations
from math import factorial
from pathlib import Path
from random import Random
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit('Assertions required.')
impl = run_path(str(Path(__file__).with_name('exchange.py')))
analyse, positions, perform = (impl[k] for k in ('analyse', 'positions', 'perform'))


def literal(p):
    N = len(p)
    isolated = [set() for _ in p]
    base = defaultdict(set)
    count = defaultdict(int)
    for b in range(N):
        edge = [(b+d) % N for d in range(1,N,2)]
        mate = {p[b]: -1}
        for i in edge:
            u,v = p[i],p[(i+1) % N]
            mate[u],mate[v] = v,u
        for i in edge:
            lo,hi = sorted([p[i],p[(i+1)%N]])
            if all(mate[t] < 0 or lo < mate[t] < hi for t in range(lo+1,hi)):
                isolated[i].add(b)
        for cut in range(N):
            u = mate[cut]
            if u < 0:
                continue
            w = (u-cut)%N-1
            if w < 2 or mate[(cut+1)%N] != (cut+w)%N:
                continue
            if all(mate[(cut+t)%N] == -1 or 2 <= (mate[(cut+t)%N]-cut)%N < w
                   for t in range(2,w)):
                key = tuple(sorted((cut,(cut+w)%N)))
                base[key].add(b)
                count[key,b] += 1
    assert all(c==2 for c in count.values())
    return isolated,base


def key(m,N):
    return tuple(sorted(((m.centre+m.radius)%N, (m.centre-m.radius-1)%N)))


def min_cover(active, N):
    if len(active)==N:
        return (N+1)//2
    i=next(i for i in range(N) if i not in active)
    runs=total=0
    for d in range(1,N+1):
        if (i+d)%N in active:
            runs+=1
        else:
            total+=(runs+1)//2
            runs=0
    return total


def check(p, with_actions=True):
    N = len(p)
    n = N//2
    a = analyse(p)
    iso,moves = literal(p)
    assert [set(positions(x,N)) for x in a.isolated] == iso,p
    assert all(0<=b<N and 0<=k<=n for b,k in a.isolated)
    confirm=impl['verify_blockers']
    assert confirm(p,a.blockers)==(not moves and not a.deletions)
    assert confirm(p,a.blockers,every=True)==(not any(iso))
    for i,(x,y) in enumerate(a.blockers):
        assert (bool(x),bool(y))==(not iso[i],not iso[i])
        if x:
            assert x+y<=n
            for j in ((i-2*x)%N,(i+2*y)%N):
                u,v=sorted((p[i],p[(i+1)%N]))
                xx,yy=p[j],p[(j+1)%N]
                assert len({u,v,xx,yy})==4 and (u<xx<v)!=(u<yy<v)
    choices={key(m,N):set(positions(m.certificate,N)) for m in a.moves}
    assert len(choices)==len(a.moves)<=N-3 and choices==moves,p
    bad = {i for i,row in enumerate(iso) if row}
    cover=set(a.cover)
    assert len(cover)==len(a.cover)==min_cover(bad,N)
    assert all(i in cover or (i+1)%N in cover for i in bad)
    assert a.deletions==[i for i in range(N) if abs(p[i]-p[(i+1)%N]) in (1,N-1)]
    # All occupied intervals at one centre. No division by two in this check.
    lookup={frozenset((u,v)):i for i,(u,v) in enumerate(zip(p,p[1:]+p[:1]))}
    for h in range(N):
        inside=None
        for r in range(1,n+1):
            j=lookup.get(frozenset(((h-r)%N,(h+r)%N)))
            if j is None:
                inside=None
            elif j in bad:
                assert len(iso[j])<=r
                if inside is None:
                    inside=iso[j]
                else:
                    assert inside <= iso[j] and inside
                    inside=iso[j]
            elif inside is not None:
                inside=set()
    if with_actions:
        for m in a.moves:
            lo,hi=key(m,N)
            changes={x:y for t in (lo,hi) for x,y in ((t,(t+1)%N),((t+1)%N,t))}
            q=tuple(changes.get(i,i) for i in p)
            assert perform(p,m)==q
            assert iso[m.inner]==choices[lo,hi] and iso[m.inner]<=iso[m.outer]
            assert a.isolated[m.inner]==m.certificate
            c=literal(q)[1]
            for u in a.moves:
                x,y=key(u,N)
                disjoint=all(i not in changes for i in (x,y,(x+1)%N,(y+1)%N))
                here=choices[x,y]
                if disjoint:
                    assert c[x,y]==here
                if u.centre==m.centre:
                    assert (x,y) in c
                    if m==u:
                        assert c[x,y]==here
    return len(moves),sum(len(b) for b in moves.values())


def zigzag(N):
    return (0,)+tuple(x%N for r in range(1,N//2+1) for x in (-r,r))


def test(limit):
    assert limit in (7,9)
    for p in ((0,), (0,1,2,3,4,5), (0,0,2,3,4), (0,1,2,3,5), (False,True,2,3,4), (0.,1,2,3,4)):
        try:
            analyse(p)
        except ValueError:
            continue
        raise AssertionError(p)
    for N in range(5,limit+1,2):
        m=cnt=roots=0
        for tail in permutations(range(1,N)):
            a,b=check((0,)+tail)
            m+=a
            roots+=b
            cnt+=1
        assert cnt==factorial(N-1)
        print('N',N,'oriented cycles',cnt,'moves',m,'moves with each base',roots)
    p=(0,2,4,1,3)
    a=analyse(p)
    assert impl['verify_blockers'](p,a.blockers,every=True)
    for defect in ((0,0),(1,0),(1,2),('1',1),(True,1),(-1,1),[0]):
        assert not impl['verify_blockers'](p,[defect]+a.blockers[1:],every=True)
    # Check geometry, including valid distances that are not nearest.
    p=(0,2,4,6,8,1,3,5,7)
    verify=impl['verify_blockers']
    assert verify(p,[(2,2)]*9,every=True)
    assert not verify(p,[(1,2)]+[(2,2)]*8,every=True)
    assert not verify(p,[(2,1)]+[(2,2)]*8,every=True)
    assert verify(p,[(0,0)]+[(2,2)]*8)
    assert not verify(p,[(0,0)]+[(2,2)]*8,every=True)
    assert verify((0,3,6,2,5,1,4),[(2,1)]*7,every=True)
    p=(0,8,5,1,10,7,4,2,9,6,3)
    a=analyse(p)
    assert not a.deletions
    moves={(m.centre,m.radius):m for m in a.moves}
    for h,d in ((0,3),(3,0)):
        q=perform(p,moves[h,1])
        check(q)
        assert not analyse(q).deletions
        assert key(moves[d,1],11) not in literal(q)[1]
        try:
            perform(q,moves[d,1])
        except ValueError:
            continue
        raise AssertionError('Stale move.')
    p=(0,7,2,4,1,6,3,5,8,10,12,9,11)
    assert not analyse(p).deletions
    assert {p[b] for b in literal(p)[1][0,6]}=={8,12,11}
    check(p)
    print('Overlapping commuting swaps and three different witnesses both checked.')
    rng=Random(142353)
    for N in range(5,102,2):
        assert check(zigzag(N),False)==(N-3,(N//2)*(N//2-1))
        assert check(tuple(range(N)),False)==(0,0)
        for i in range(7):
            p=list(range(N))
            rng.shuffle(p)
            check(tuple(p))
    print('All 49 odd sizes 5..101 agree on 7 shuffled cycles per size and two extremal families.')
    if limit>7:
        for N in (1001,10001,100001):
            a=analyse(zigzag(N))
            assert len(a.moves)==N-3
            assert sum(m.certificate[1] for m in a.moves)==(N//2)*(N//2-1)
            print('Zigzag',N,'moves',len(a.moves),'explicit incidences',sum(m.certificate[1] for m in a.moves))
    print('[OK] Semantics of compressed isolation, moves, witnesses and minimum covers.')


if __name__=='__main__':
    test(int(sys.argv[1]))
