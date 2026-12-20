"""Shortest paths of labelled words. A move with several bases is counted once."""
from collections import Counter
from hashlib import sha256
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path
if not __debug__:
    raise SystemExit('Assertions required.')

here=Path(__file__).resolve().parent
raw=run_path(str(here/'examples.py'))
edges=raw['edges']
scan,step=(raw['cross'][f] for f in ('analyse','perform'))


def front(p):
    # First arrival from a literal scan. Stop at the whole first accepting layer.
    visited={p}
    wave={p:1}
    sizes=[]
    while wave:
        sizes.append(len(wave))
        out=sum(v for q,v in wave.items() if raw['unit'](q))
        if out:return len(sizes)-1,out,sizes
        nxt=Counter()
        for q,weight in wave.items():
            for v,_ in edges(q):
                if v not in visited:nxt[v]+=weight
        visited.update(nxt)
        wave=nxt
    raise AssertionError('No exit.')


@lru_cache(maxsize=50000)
def backward(p,limit):
    # Count walks of length at most limit ending at their first opportunity.
    # A cycle can be possible here. It cannot occur at the minimum.
    data=scan(p)
    if data.deletions:return 1
    if limit==0:return 0
    further={tuple(step(p,u)) for u in data.moves}
    return sum(backward(q,limit-1) for q in further)


def trails(p,d):
    if raw['unit'](p):
        assert d==0
        yield ()
        return
    if d==0:return
    for nxt,_ in edges(p):
        for path in trails(nxt,d-1):yield (nxt,)+path


def second():
    initial,actions=raw['second']()
    p=tuple(int(x,16) for x in initial)
    d,count,sizes=front(p)
    assert sizes==[1,2,2,3,3,2,1,1]
    proposed={x+y+'T' for x,y in product(['UVU','VUV'],['WZW','ZWZ'])}
    proposed.add('UVWUZWT')
    paths=set()
    for route in sorted(proposed):
        q=p
        trace=[]
        for a in route:
            q=raw['apply'](q,actions[a])
            trace.append(q)
        assert tuple(trace) not in paths
        paths.add(tuple(trace))
        print(route,*map(raw['show'],trace))
    actual=list(trails(p,7))
    assert len(actual)==len(paths)==count==5 and set(actual)==paths and d==7
    print('Second example, layer widths',sizes,'exactly',count,'shortest word paths.')


def main():
    source=(raw['base']/'words.tsv').read_bytes()
    assert sha256(source).hexdigest()=='a14ff6bb13b00ff10682a192792c76f40c614451d750dea0015bba9d36891b31'
    assert source.decode().splitlines()==raw['rows'] and len(set(raw['rows']))==2706
    second()
    totals=Counter()
    for row in raw['rows']:
        n,d,*u=map(int,row.split())
        p=tuple(u)
        optimum,count,sizes=front(p)
        assert optimum==d and backward(p,d-1)==0 and backward(p,d)==count
        totals[n,d,count]+=1
    for (n,d,count),amount in sorted(totals.items()):
        print(n,d,count,amount)
    assert sum(totals.values())==2706
    assert totals=={(9,1,1):252,(9,1,2):144,
                    (11,2,1):1012,(11,2,2):792,(11,2,3):44,(11,2,4):22,
                    (13,4,1):156,(13,4,2):52,(13,4,3):52,
                    (15,7,1):60,(15,7,3):60,(15,7,5):60}
    print('[OK] Two independent counts of shortest word sequences for every listed start.')


if __name__=='__main__':main()
