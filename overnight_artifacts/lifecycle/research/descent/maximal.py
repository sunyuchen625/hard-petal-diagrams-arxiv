"""Expand the maximal finite distances by a literal search over all cuts.

The oriented starting words are rooted at height 0. During a search all
position indices and height labels are retained. No code for either census
or for compressed exchange detection is used here.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import sys
if not __debug__:
    raise SystemExit('Assertions required.')


def unit(p):
    n=len(p)
    return [(i,x if (p[(i+1)%n]-x)%n==1 else p[(i+1)%n])
            for i,x in enumerate(p) if (p[(i+1)%n]-x)%n in (1,n-1)]


def apply(p,step):
    b,c,w=step
    n=len(p)
    assert 0<=c<n and 0<=b<n and 2<=w<n-1
    shifted=tuple((v-c)%n for v in p)
    q=shifted[b+1:]+shifted[:b]
    pairs={tuple(sorted(q[i:i+2])) for i in range(0,n-1,2)}
    assert (0,w+1) in pairs and (1,w) in pairs
    assert all((2<=u<w)==(2<=v<w) for u,v in pairs)
    f={0:1,1:0,w:w+1,w+1:w}
    return tuple((f.get(v,v)+c)%n for v in shifted)


@lru_cache(maxsize=30000)
def edges(p):
    n=len(p)
    moves={}
    for b in range(n):
        q=p[b+1:]+p[:b]
        mate=dict(zip(q[0::2],q[1::2],strict=True))
        mate.update(zip(q[1::2],q[0::2],strict=True))
        for c in range(n):
            if c==p[b]:continue
            w=(mate[c]-c)%n-1
            if w<2 or mate.get((c+1)%n)!=(c+w)%n:continue
            inside={(c+i)%n for i in range(2,w)}
            if any(mate[x] not in inside for x in inside if x in mate):continue
            step=(b,c,w)
            z=apply(p,step)
            assert z!=p
            moves.setdefault(z,step)
    return tuple(sorted(moves.items()))


def search(p):
    # Retain the complete front up to and including the *first* hit level.
    seen={p}
    wave={p:()}
    levels=[1]
    while wave:
        for q in sorted(wave):
            choices=unit(q)
            if choices:
                i,c=choices[0]
                n=len(q)
                v=[(x-c)%n for x in q]
                assert set((v[i],v[(i+1)%n]))=={0,1}
                end=[x-2 for j,x in enumerate(v) if j not in (i,(i+1)%n)]
                assert sorted(end)==list(range(n-2))
                return levels,wave[q],q,(i,c),end
        nxt={}
        for q in sorted(wave):
            assert not unit(q)
            for z,step in edges(q):
                if z not in seen:
                    seen.add(z)
                    nxt[z]=wave[q]+(step,)
        wave=nxt
        levels.append(len(nxt))
    raise AssertionError(('The given distance should be finite.',p))


def check(source):
    by_n=Counter()
    examples={}
    words=set()
    for row in source.read_text().splitlines():
        n,d,*r=map(int,row.split())
        p=tuple(r)
        assert sorted(p)==list(range(n)) and p[0]==0 and p not in words
        words.add(p)
        levels,path,q,delete,end=search(p)
        assert len(levels)==d+1 and len(path)==d
        cur=p
        for step in path:
            assert not unit(cur)
            cur=apply(cur,step)
        assert cur==q and unit(cur)
        by_n[n,d]+=1
        if n not in examples:
            examples[n]=dict(N=n,distance=d,starting_word=p,level_sizes=levels,
                             steps_b_c_w=path,before_deletion=q,delete_i_c=delete,after_deletion=end)
    assert by_n=={(9,1):396,(11,2):1870,(13,4):260,(15,7):180}
    for entry in examples.values():
        print(entry['N'],entry['distance'],entry['level_sizes'],entry['starting_word'])
    print('All farthest words checked directly:',dict(by_n))
    return json.dumps(list(examples.values()),indent=2)+'\n'


if __name__=='__main__':
    assert len(sys.argv)==3
    data=check(Path(sys.argv[1]))
    target=Path(sys.argv[2])
    if target.exists():assert target.read_text()==data
    else:
        with target.open('x') as file:file.write(data)
    print('[OK] Direct minimality at all four positive maxima.')
