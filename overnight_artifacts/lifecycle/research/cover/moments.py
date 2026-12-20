"""Exact factorial moments from height intervals and gaps in the reading order.

For odd N>3k compute E[(X)_r (Y)_j]/2**r, k=r+j <= 4. A component
is a connected union of closed height supports, including the midpoint
of a two-step event. Different components can be adjacent without sharing
a vertex. No choices of N or of fitted coefficients enter the expansion.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from functools import lru_cache
import sys

if not __debug__:
    raise SystemExit('Assertions required.')


def fall(a,b):
    return prod(range(a-b+1,a+1))


@lru_cache(None)
def connected(k):
    """Increasing list of (start, length of edge)."""
    if k==1:
        return (((0,1),),((0,2),))
    return tuple(events+((p,d),) for events in connected(k-1)
                 for p in range(events[-1][0],1+max(a+b for a,b in events))
                 for d in (1,2) if (p,d)>events[-1])


def separate(k,low=()):
    if k==0:
        yield ()
    for size in range(1,k+1):
        for block in connected(size):
            if block>=low:
                for rest in separate(k-size,block):
                    yield (block,)+rest


def pack(blocks):
    s=0
    edges=[]
    for block in blocks:
        edges.extend((s+a,s+a+d) for a,d in block)
        s+=1+max(a+d for a,d in block)
    return s,tuple(sorted(edges))


def forest(s,edges):
    graph=[[] for _ in range(s)]
    for a,b in edges:
        graph[a].append(b)
        graph[b].append(a)
    if any(len(t)>2 for t in graph):
        return None
    paths=[]
    seen=set()
    for i,row in enumerate(graph):
        if i in seen or len(row)>1:
            continue
        p=[i]
        seen.add(i)
        while True:
            nxt=[j for j in graph[p[-1]] if j not in seen]
            if not nxt:
                break
            assert len(nxt)==1
            p.extend(nxt)
            seen.update(nxt)
        paths.append(tuple(p))
    if len(seen)<s:
        return None
    assert len(paths)==s-len(edges)
    return paths


def good(s,edges):
    """Count order, orientation and parity patterns by number of odd gaps."""
    paths=forest(s,edges)
    if paths is None:
        return Counter()
    checks=[(a,a+1,b) for a,b in edges if b==a+2]
    mids={m for a,m,b in checks}
    change=[]
    weight=1
    for path in paths:
        if len(path)==1:
            change.append((path,))
        elif len(path)==2 and not mids.intersection(path):
            # Neither endpoint can act as a midpoint.
            weight*=2
            change.append((path,))
        else:
            change.append((path,path[::-1]))
    g=len(paths)
    result=Counter()
    for oriented in product(*change):
        for tail in permutations(oriented[1:]):
            seq=(oriented[0],)+tail
            position=[None]*s
            # Residue in the compressed word, and block index.
            cursor=0
            for i,path in enumerate(seq):
                for a in path:
                    position[a]=(cursor,i)
                    cursor+=1
            conditions=[]
            for a,m,b in checks:
                d,i=min(position[a],position[b])
                u,j=position[m]
                assert abs(position[a][0]-position[b][0])==1
                # If the midpoint comes later, add N to the difference.
                # Otherwise no wrap. Only the intervening gap bits matter.
                mask=(1<<i)-1 ^ ((1<<j)-1)
                want=(1-d+u-int(u>d))%2
                conditions.append((mask,want))
            for bits in range(1<<(g-1)):
                count=bits.bit_count()
                # The final gap closes the cycle of odd length.
                odd=count+(1-s-count)%2
                if all((bits&mask).bit_count()%2==target for mask,target in conditions):
                    result[odd]+=weight
    return result


def factors(s,h,k,odd,count):
    """Leading Laurent coefficients at 1/N=0 of one unlabelled shape.

    There are h height components. Global height placement and the
    denominator (N)_s cancel to 1/(N-1)_{s-h}. The position numerator
    is N times a binomial with lower index g-1, g=s-k.
    """
    g=s-k
    c=k-h
    if c>2:
        return (Q(0),)*3
    v=Q(count,2**(g-1)*factorial(g-1))
    row=[v,Q(0),Q(0)]
    for i in range(1,g):
        a=2*i-s-odd
        for j in (2,1):
            row[j]+=row[j-1]*a
    for i in range(1,s-h+1):
        for j in (1,2):
            row[j]+=row[j-1]*i
    return tuple([Q(0)]*c+row[:3-c])


def build():
    # Key = (r,j,S,number of height components,number of odd gaps).
    # Unlabelled shapes have a stabilizer for repeated components.
    terms=defaultdict(Q)
    terms[(0,0,0,0,0)]=Q(1)
    for k in range(1,5):
        stats=Counter()
        for blocks in separate(k):
            s,edges=pack(blocks)
            r=sum(b==a+1 for a,b in edges)
            j=k-r
            mult=Q(factorial(r)*factorial(j),
                   2**r*prod(factorial(n) for n in Counter(blocks).values()))
            row=good(s,edges)
            stats['multisets']+=1
            stats['nonzero']+=bool(row)
            for odd,n in row.items():
                terms[r,j,s,len(blocks),odd]+=mult*n
        print('k',k,dict(stats))
    return dict(terms)


def evaluate(terms,n):
    assert n%2 and n>12
    values=defaultdict(Q)
    for (r,j,s,h,o),count in terms.items():
        k=r+j
        if not k:
            values[0,0]+=count
            continue
        g=s-k
        assert (n-s-o)%2==0
        ways=n*comb((n-s-o)//2+g-1,g-1)
        values[r,j]+=count*Q(ways,fall(n-1,s-h))
    return dict(values)


def coeffs(terms):
    res=defaultdict(lambda:[Q(0)]*3)
    for (r,j,s,h,o),count in terms.items():
        t=factors(s,h,r+j,o,count) if s else (Q(1),Q(0),Q(0))
        for i in range(3):
            res[r,j][i]+=t[i]
    assert len(res)==15
    for (r,j),(a,b,c) in res.items():
        assert a==1 and b==r+2*j-comb(r,2)-comb(j,2)
        print((r,j),'  '.join(map(str,(a,b,c))))
    return dict(res)


def newton(table):
    """Return coefficients in ordinary powers s=z-1 and t=w-1.

    For a falling monomial (r)_a (j)_b summation against the exponential
    series replaces it by (2s)^a t^b.
    """
    polys=[]
    for d in range(3):
        v={}
        for a in range(5):
            for b in range(5-a):
                diff=sum((-1)**(a+b-i-j)*comb(a,i)*comb(b,j)*table[i,j][d]
                         for i in range(a+1) for j in range(b+1))
                if diff:
                    assert a+b<=2*d
                    v[a,b]=diff*Q(2**a,factorial(a)*factorial(b))
        polys.append(v)
        print('PGF',d,[(key,str(c)) for key,c in v.items()])
        print('at zero counts',sum((-1)**(a+b)*c for (a,b),c in v.items()))
    return polys


if __name__=='__main__':
    data=build()
    polys=newton(coeffs(data))
    if len(sys.argv)==2:
        with open(sys.argv[1],'x') as f:
            for key,c in sorted(data.items()):
                print(*key,c,file=f)
    for n in (13,15,21,101):
        v=evaluate(data,n)
        assert v[1,0]==Q(n,n-1) and v[0,1]==Q(n,n-2)
        print('N',n,'normalized moment (0,4)',v[0,4])
