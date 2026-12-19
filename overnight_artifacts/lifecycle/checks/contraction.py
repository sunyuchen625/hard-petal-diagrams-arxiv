"""Independent circle and gap tests, including the converse to the return lemma.

Only height lifts with ordinary cuts are needed. At seven petals all 720
cyclic words and all ordinary insertions are checked. Use python3 -I.
"""
from collections import Counter
from itertools import permutations
from random import Random
from runpy import run_path

if not __debug__:
    raise SystemExit("Please enable assertions")
reader = run_path('scripts/verify_overnight_manuscript.py')
move,cut,orbit = (reader[x] for x in ('move','cut','orbit'))
chords = run_path('scripts/verify_overnight_chords.py')
stats=Counter()

def height(p):
    """Direct count from the circular crossing relation, without a mate table."""
    n=len(p)
    best=0
    for i in range(n):
        t=p[i+1:]+p[:i]
        pairs=list(zip(t[::2],t[1::2]))
        good=len(pairs)
        for a,b in pairs:
            d=(b-a)%n
            for u,v in pairs:
                if a!=u and (((u-a)%n<d) != ((v-a)%n<d)):
                    good-=1
                    break
        best=max(best,good)
    return best

def descents(p):
    return sum(a>b for a,b in zip(p,p[1:]+p[:1]))

def check(p):
    n=len(p)
    assert {descents(q) for q in orbit(p)}=={descents(p)}
    stats['words']+=1
    old=height(p)
    assert old==max(Counter(h for a,b,h in chords['isolate'](p)).values(),default=0)
    for i,x in enumerate(p):
        y=p[(i+1)%n]
        if (x-y)%n not in (1,n-1):
            continue
        low=x if (y-x)%n==1 else y
        q=tuple((a-low)%n for a in p[i:]+p[:i])
        assert cut(q) in orbit(p) and set(q[:2])=={0,1}
        inserted=move(q,'I-0,0' if q[0]==0 else 'I+0,0')
        out=move(inserted,'D2')
        assert out==cut(q[:2][::-1]+q[2:]) and out not in orbit(p)
        assert abs(descents(out)-descents(q))==1
        stats['gap_swaps']+=1
    best=0
    for m in range(n+1):
        lifted=tuple(x+2*(x>=m) for x in p)
        for j in range(n):
            for pair in ((m,m+1),(m+1,m)):
                q=lifted[:j]+pair+lifted[j:]
                new=height(q)
                assert new<=old+1
                best=max(best,new)
                stats['insertions']+=1
    assert best==old+1
    if n<=7:
        assert bool(old)==any(next(reader['exchanges'](
            move(p,f'I{s}{j},{m}')),None) is not None
            for m in range(n+1) for j in range(n) for s in ('+','-'))

for n in (5,7):
    for v in permutations(range(1,n)):
        check((0,)+v)
    print(n,dict(stats),flush=True)
rng=Random(261220)
for n in (9,11,13,15,17):
    for _ in range(24):
        check(tuple(rng.sample(range(n),n)))
q=tuple(range(7))
p=(0,1,4,2,6,3,5)
v=(0,3,4,1,6,2,8,5,7)
assert move(p,'I+1,3')==v and height(p)==3 and height(v)<4
print('A non-maximizing insertion',p,height(p),v,height(v))
assert height(q)==3 and not any(list(reader['exchanges'](v)) for v in orbit(q))
assert stats['words']==864
print('[OK] One-insertion maximum, direct ordinary cut, gap converse, fixed-output counterexample',dict(stats))

# The Euclidean quotient controls the exact number of odd runs.
from math import gcd
from itertools import groupby
total=0
for n in range(5,402,2):
    for s in range(2,n//2+1):
        if gcd(n,s)!=1:
            continue
        q,r=divmod(n,s)
        marks=[(j*s)%n<s for j in range(2,n)]
        starts=[1]+[j+2 for j,x in enumerate(marks) if x]+[n]
        assert starts==[1]+[(i*n+s-1)//s for i in range(1,s)]+[n]
        widths=[v-u for u,v in zip(starts,starts[1:])]
        assert widths.count(q)==s-r+1 and widths.count(q+1)==r-1
        k=sum(len(list(u))%2 for _,u in groupby(marks))
        assert k==(2*s-r if q%2==0 else s+r-2)
        if s>=3:
            assert k>=3
        if n<=41:
            word=tuple((j*s)%n for j in range(n))
            for j in range(n):
                w=word[j:]+word[:j]
                lo,hi=sorted(w[:2])
                assert k==sum(len(list(a))%2 for _,a in groupby(lo<x<hi for x in w[2:]))
        total+=1
print('[OK] Stride formula for odd N up to 401, all edge cuts up to 41.',total,'coprime cases.')

