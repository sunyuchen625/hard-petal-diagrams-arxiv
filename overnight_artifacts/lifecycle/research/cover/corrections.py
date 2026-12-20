"""Read local three-edge corrections directly in fixed cyclic slots.

For the leading coefficient take positive gaps between all disjoint paths.
The small-height labels occupy consecutive heights, translated if needed.
Ordinary fillers have distinct heights on the unused arc. No assumption is
made about the orientation of any prescribed traversal edge. The filler
order represents parity only. Unit edges among those fillers are ignored.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial

if not __debug__:
    raise SystemExit('Assertions required.')


def perfect(seq):
    if not seq:
        yield ()
        return
    a,*tail=seq
    for b in tail:
        if b==a+1:
            continue
        for more in perfect([x for x in tail if x!=b]):
            yield ((a,b),)+more


def classify(vertices,edges):
    # Explicitly write out every base matching. Check each forced edge
    # by the condition that every other matched pair lies on one side.
    n=len(vertices)
    bases={}
    for i,h in enumerate(vertices):
        seq=vertices[i+1:]+vertices[:i]
        pairs={tuple(sorted((x,y))) for x,y in zip(seq[::2],seq[1::2])}
        bases[h]=pairs
    bad=set()
    for x,y in edges:
        if any((x,y) in p and all((x<a<y)==(x<b<y) for a,b in p) for p in bases.values()):
            bad.add((x,y))
    return bases,bad


def cover(edges):
    vertices=sorted({h for e in edges for h in e})
    return next(d for d in range(len(edges)+1) if any(all(
        x in choice or y in choice for x,y in edges) for choice in combinations(vertices,d)))


def blocks(edges):
    vertices=tuple(range(min(min(e) for e in edges), max(max(e) for e in edges)+1))
    todo=list(edges)
    paths=[]
    while todo:
        path=list(todo.pop())
        while True:
            for a,b in todo:
                if a in path or b in path:
                    old,new=(a,b) if a in path else (b,a)
                    assert new not in path and old in (path[0],path[-1])
                    if old==path[0]:
                        path.insert(0,new)
                    else:
                        path.append(new)
                    todo.remove((a,b))
                    break
            else:
                break
        paths.append(tuple(path))
    paths.extend((i,) for i in vertices if not any(i in p for p in paths))
    assert len(paths)==len(vertices)-3
    return paths,vertices


def representatives(paths,vertices):
    # Each parity vector has the same leading weight, obtained from the
    # highest term of the stars-and-bars polynomial in the free gaps.
    g=len(paths)
    w=F(1,factorial(g-1)*2**(g-1))
    for oriented in product(*[(p,p[::-1]) if len(p)>1 else (p,) for p in paths]):
        for suffix in permutations(oriented[1:]):
            for gaps in product((1,2),repeat=g):
                if (len(vertices)+sum(gaps))%2==0:
                    continue
                word=[]
                x=max(vertices)+1
                for i,p in enumerate((oriented[0],)+suffix):
                    # Six extra letters in the first gap keep the
                    # complementary height arc longer than either local side.
                    d=gaps[i]+6*(not i)
                    word.extend(p)
                    word.extend(range(x,x+d))
                    x+=d
                yield tuple(word),w


def edge_coefficient(a):
    end=a+1
    primary=(0,end)
    hit=Counter()
    for hole in ([None] if a==4 else range(1,end)):
        for short in perfect([x for x in range(1,end) if x!=hole]):
            edges=(primary,)+short
            paths,vertices=blocks(edges)
            total=F()
            for word,w in representatives(paths,vertices):
                bases,bad=classify(word,edges)
                if primary not in bad:
                    continue
                if a==5:
                    assert set(edges)<=bases[hole]
                marked={e for e in edges if e[1]-e[0]==2 and e in bases[e[0]+1]}
                marked.update(e for e in edges if e[1]-e[0]==4 and
                              {e,(e[0]+1,e[1]-1)}<=bases[e[0]+2])
                assert bad==marked|{primary} and cover(bad)==cover(marked)+1
                total+=w
                hit[cover(marked)]+=w
            print('short side',a,'base',hole,'internal matching',short,'total',total)
            assert total==(6 if a==4 else 1)
    return hit


def exits():
    tally=[]
    for last in ((0,2),(2,4),(-1,1),(3,5)):
        edges=((0,4),(1,3),last)
        paths,vertices=blocks(edges)
        p=Counter()
        for word,w in representatives(paths,vertices):
            bases,bad=classify(word,edges)
            if not set(edges[:2])<=bases[2]:
                continue
            assert set(edges[:2])<=bad
            # The height swaps of a short exchange. Require a new unit.
            flip={0:1,1:0,3:4,4:3}
            gaps=[abs(flip.get(x,x)-flip.get(y,y)) for x,y in edges]
            assert gaps[-1]==1 and min(gaps[:2])>1
            p[cover(bad)]+=w
        assert set(p)=={2}
        tally.append(p[2])
    assert tally==[2,2,1,1]
    print('Exit coefficients at degree two',*[str(v) for v in tally])


def overlap():
    p=(2,6,8,1,3,5,10,7,9,0,4)
    assert all((x-y)%11 not in (1,10) for x,y in zip(p,p[1:]+p[:1]))
    forced={(0,4),(1,3),(2,6),(3,5)}
    bases,actual=classify(p,forced)
    assert {(0,4),(1,3)}<=bases[2] and {(2,6),(3,5)}<=bases[4]
    assert actual==forced and cover(actual)==3
    print('The two distinct internal edges of L_0 and L_2 share vertex 3.')


def main():
    overlap()
    a=edge_coefficient(4)
    b=edge_coefficient(5)
    assert a=={0:F(3,2),1:3,2:F(3,2)}
    assert b=={0:F(5,2),1:2,2:F(3,2)}
    assert a+b=={0:4,1:5,2:3}
    print('Long-edge coefficients by cover before adding the edge',a+b)
    exits()
    print('[OK] Local weights recomputed from base matchings and vertex covers.')


if __name__=='__main__':
    main()
