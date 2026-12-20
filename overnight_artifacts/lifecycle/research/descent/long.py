"""A family with long finite exchange distance and no insertion.

Run without arguments for deterministic checks. With an odd N >= 49
the JSON gives one ordinary-cut witness. Positions start at zero.
"""
from collections import deque
from itertools import chain,permutations
from math import factorial
from pathlib import Path
from random import Random
from runpy import run_path
import json
import sys

if not __debug__:
    raise SystemExit('Assertions required.')
here=Path(__file__).resolve().parent
lib=run_path(str(here.parent/'exchanges'/'literal.py'))
analyse,perform,literal,key=(lib[k] for k in ('analyse','perform','literal','key'))


def split(N):
    if type(N) is not int or N<49 or N%2!=1:
        raise ValueError('Use an odd N >=49.')
    n=(N-1)//2
    b=n%3
    s=((n-4*b-9)//3)%3
    k=(n-4*b-9-3*s)//9
    assert k>=1 and 18*k+8*b+19+6*s==N
    return 3*k+b,s


def paths(t,s):
    k,b=divmod(t,3)
    assert k>=1 and s>=0
    u=18+12*k+6*b+6*s
    connectors=set(range(8,8+12*k,2))|{8+12*k+3*i for i in range(2*b)}
    assert len(connectors)==2*t and all(8<=j<=u-12 and j+1 not in connectors
                                       for j in connectors)
    paths=[]
    for c in range(3):
        ends=sorted(x for x in connectors if x%3==c)
        spare=set(range(c,u,3))-connectors
        assert len(ends)==2*k+(2*b if c==2 else 0)
        block={0:(3,0,6),1:(),2:(u-4,u-1,u-7)}[c]
        assert all(x in spare for x in block)
        paths.append((ends[0],*block,*sorted(spare-set(block)),ends[1]))
        paths.extend(zip(ends[2::2],ends[3::2]))
    assert len(paths)==t and all(len(row)%2==0 for row in paths)
    assert sorted(chain.from_iterable(paths))==list(range(u))
    return [tuple(t+1+j for j in row) for row in paths]


def place(parts,order):
    t=len(parts)
    N=2*t+1+sum(map(len,parts))
    assert sorted(order)==list(range(1,t+1))
    p=[0]
    for r,row in zip(order,parts,strict=True):
        p.extend((r,N-r,*row))
    return tuple(p)


def moves_in_any_cut(p):
    # First test just four labels. This does not use the isolated-chord scan.
    n=len(p)
    edges={frozenset((p[i],p[(i+1)%n])) for i in range(n)}
    possible=set()
    for e in edges:
        for a in e:
            v,=e-{a}
            f=frozenset(((a+1)%n,(v-1)%n))
            if len(e|f)==4 and f in edges:possible.add(tuple(sorted((a,(v-1)%n))))
    return possible


def observe(p,t,q,deep=False):
    n=len(p)
    expected={(r,n-r-1) for r in range(1,t)}
    assert moves_in_any_cut(p)==expected
    scan=analyse(p)
    assert {(m.centre,m.radius) for m in scan.moves}=={(0,r) for r in range(1,t)}
    assert scan.deletions==([0] if q==1 else [])
    assert p[0]==0 and p[1]==q and p[2]==n-q
    if deep:
        actual=literal(p)[1]
        assert set(actual)==expected and all(0 in b for b in actual.values())
        recut=tuple((a+t)%n for a in p)
        assert [i for i in range(n) if abs(recut[i]-recut[(i+1)%n])==1]==scan.deletions
        keys={(t-r-1,t+r) for r in range(1,t)}
        assert set(literal(recut)[1])==keys
        flip=tuple((-a)%n for a in p[::-1])
        assert set(literal(flip)[1])==expected
    return scan


def shortest(t,s):
    # No restriction on centres. Search until *any* target has been reached.
    first=place(paths(t,s),range(t,0,-1))
    frontier=deque([(first,0)])
    seen={first}
    while frontier:
        p,d=frontier.popleft()
        a=analyse(p)
        if a.deletions:return d,len(seen)
        for m in a.moves:
            q=tuple(perform(p,m))
            if q not in seen:
                frontier.append((q,d+1))
                seen.add(q)
    raise AssertionError('No deletion reachable')


def path(N,deep=False):
    t,s=split(N)
    p=place(paths(t,s),range(t,0,-1))
    assert len(p)==N and 6*(t-1)>=N-41
    word=[(a+t)%N for a in p]
    v=word[:]
    actions=[]
    for q in range(t,0,-1):
        info=observe(p,t,q,deep)
        assert v==[(a+t)%N for a in p]
        if q==1:break
        # Use m=t-q and w=t+q-1 in the original exchange rule.
        m,w=t-q,t+q-1
        assert 0<=m<m+1<w<w+1<N and v[0]==t
        pairs=[v[i:i+2] for i in range(1,N,2)]
        assert [w+1,m] in pairs and [w,m+1] in pairs
        assert all((m+1<a<w)==(m+1<b<w) for a,b in pairs)
        swap={m:m+1,m+1:m,w:w+1,w+1:w}
        v=[swap.get(a,a) for a in v]
        actions.append([m,w])
        move,=[a for a in info.moves if a.radius==q-1]
        p=tuple(perform(p,move))
    assert v[1]-v[0]==1 and len(actions)==t-1
    return dict(N=N,t=t,s=s,word=word,base_position=0,exchanges_m_w=actions,
                before_deletion=v,delete_at_position=0)


def verify():
    for N in range(49,5000,2):
        t,s=split(N)
        assert 6*(t-1)>=N-41 and t>=3 and s<=2
    print('Every odd size 49..4999 satisfies the parameter bound.')
    # The free parameter in a longer outside list cannot replace the
    # quotient and remainder choice at fixed N.
    assert split(55)==(6,0)
    for t,s,minimum in ((3,3,2),(6,0,5)):
        p=place(paths(t,s),range(t,0,-1))
        assert len(p)==55
        observe(p,t,t,True)
        d,states=shortest(t,s)
        assert d==t-1==minimum
        assert (6*d>=55-41)==(s==0)
        print('N=55, (t,s)',(t,s),'minimum',d,'seen at first hit',states)
    rng=Random(173)
    total=0
    for t in range(3,8):
        parts=paths(t,0)
        for perm in permutations(range(1,t+1)):
            p=place(parts,perm)
            observe(p,t,perm[0],t<=4)
            total+=1
        d,seen=shortest(t,0)
        assert d==t-1
        print('t',t,'N',len(p),'all orders',factorial(t),'BFS',d,'seen at first hit',seen)
    print('Total orders checked',total)
    for t in range(8,51):
        parts=paths(t,t%3)
        for j in range(7):
            rng.shuffle(parts)
            order=list(range(1,t+1))
            rng.shuffle(order)
            p=place(parts,order)
            observe(p,t,order[0],t<=9 and j==0)
    for N in range(49,324,2):
        obj=path(N,N<=61)
        if N in (49,51,53,55,57,59,65,101,203,323):
            print('Size',N,'minimum exchanges',len(obj['exchanges_m_w']))
    # The six controls alter input and endpoint conventions.
    tests=0
    for bad in (0,47,48,50,True):
        try:split(bad)
        except ValueError:tests+=1
    p=place(paths(3,0),(3,2,1))
    q=list(p)
    i=q.index(len(q)-4)
    q[3],q[i]=q[i],q[3]
    assert sorted(q)==list(range(len(p))) and q!=list(p)
    assert 2 in analyse(q).deletions
    try:observe(tuple(q),3,3)
    except AssertionError:tests+=1
    assert tests==6
    print('Rejected five out-of-domain sizes and one change of a connector.')
    print('[OK] All checks of the finite-distance family.')


if __name__=='__main__':
    if len(sys.argv)==1:verify()
    else:
        assert len(sys.argv)==2
        print(json.dumps(path(int(sys.argv[1]))))
