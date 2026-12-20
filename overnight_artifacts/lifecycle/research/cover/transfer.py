"""Second-order cover law using unordered families of marked intervals.

Length 1 means U, length 2 means V, length 4 means a short exchange L.
A selected L requires the nested V *in the reading test only*. It does not
add that V to a subset used to compute the difference of the graph cost.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, prod, comb
from functools import lru_cache
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit('Assertions required.')
ordinary=run_path(str(Path(__file__).with_name('moments.py')))
pack,forest,factors=(ordinary[n] for n in ('pack','forest','factors'))


@lru_cache(None)
def connected(k):
    if k==1:
        return (((0,1),),((0,2),),((0,4),))
    return tuple(events+((a,d),) for events in connected(k-1)
                 for a in range(events[-1][0],1+max(i+j for i,j in events))
                 for d in (1,2,4) if (a,d)>events[-1]
                 and (d!=4 or sum(t==4 for s,t in events)<2))


def configurations(k,limit=2,low=()):
    if k==0:
        yield ()
    for h in range(1,k+1):
        for block in connected(h):
            left=limit-sum(t==4 for s,t in block)
            if left>=0 and block>=low:
                for rest in configurations(k-h,left,block):
                    yield (block,)+rest


def delta(edges):
    # Choose one incident vertex per edge and minimize over the choices.
    d=Counter()
    for included in product((0,1),repeat=len(edges)):
        subset=[e for e,yes in zip(edges,included) if yes]
        if any(b==a+1 for a,b in subset):
            continue
        tau=min(len(set(p)) for p in product(*subset))
        d[tau]+=(-1)**(len(edges)-len(subset))
    return {a:b for a,b in d.items() if b}


@lru_cache(None)
def bitsets(g,sparity):
    # One bit for each parity vector on the first g-1 gaps. The last
    # gap is forced. Bitwise intersection imposes the individual tests.
    ways=(1<<(1<<(g-1)))-1
    keep=defaultdict(int)
    for assignment in range(1<<(g-1)):
        one=assignment.bit_count()
        keep[one+(1-sparity-one)%2]|=1<<assignment
    pairs={}
    for i in range(g):
        for j in range(i,g):
            mask=(1<<j)-(1<<i)
            even=sum(1<<a for a in range(1<<(g-1)) if (a&mask).bit_count()%2==0)
            pairs[i,j]=pairs[j,i]=(even,ways^even)
    return ways,keep,pairs


def gaps(s,required):
    paths=forest(s,required)
    if paths is None:
        return Counter()
    checks=tuple((a,(a+b)//2,b) for a,b in required if b>a+1)
    mids={y for x,y,z in checks}
    weight=1
    choices=[]
    for p in paths:
        if len(p)==1:
            choices.append((p,))
        elif len(p)==2 and not set(p)&mids:
            choices.append((p,))
            weight*=2
        else:
            choices.append((p,p[::-1]))
    allbits,counts,admissible=bitsets(len(paths),s%2)
    total=Counter()
    for oriented in product(*choices):
        for t in permutations(oriented[1:]):
            loc=[None]*s
            j=0
            for i,path in enumerate((oriented[0],)+t):
                for y in path:
                    loc[y]=(j,i)
                    j+=1
            valid=allbits
            for x,y,z in checks:
                a,i=min(loc[x],loc[z])
                b,l=loc[y]
                parity=1^(a&1)^(b&1)^int(b>a)
                valid&=admissible[i,l][parity]
                if not valid:
                    break
            if valid:
                for o,group in counts.items():
                    total[o]+=weight*(valid&group).bit_count()
    return total


def collect():
    # Each coefficient is indexed by k, U count, L count, union size, component
    # count, number of forced edges, odd gaps and degree in w.
    result=defaultdict(F)
    for k in range(1,5):
        stat=Counter()
        for blocks in configurations(k):
            h=len(blocks)
            s,chosen=pack(blocks)
            r=sum(b-a==1 for a,b in chosen)
            L=sum(b-a==4 for a,b in chosen)
            req=tuple(sorted(set(chosen)|{(a+1,b-1) for a,b in chosen if b-a==4}))
            e=len(req)
            assert e-h>=L
            # Keep every configuration with at most two L, even if it
            # only contributes beyond second order.
            stat['total']+=1
            d=delta(chosen)
            div=prod(factorial(i) for i in Counter(blocks).values())
            vals=gaps(s,req)
            if not sum(vals.values()):
                continue
            stat['admissible']+=1
            if e-h<=2:
                stat['through_second']+=1
            for deg,v in d.items():
                for odd,a in vals.items():
                    if a:
                        result[k,r,L,s,h,e,odd,deg]+=F(v*a,div)
        print('k',k,dict(stat))
    return {key:c for key,c in result.items() if c}


def evaluate(terms,n):
    assert n>=17 and n%2
    table=defaultdict(F)
    for (k,r,L,s,h,e,o,w),m in terms.items():
        g=s-e
        assert (n-s-o)%2==0
        a=(n-s-o)//2+g-1
        assert a>=0
        table[k,r,L,w]+=m*F(n*comb(a,g-1),ordinary['fall'](n-1,s-h))
    return {a:b for a,b in table.items() if b}


def recover(terms):
    table=defaultdict(F)
    table[0,0,0]=F(1)
    for (k,r,L,s,h,e,o,w),m in terms.items():
        for d,x in enumerate(factors(s,h,e,o,m)):
            table[d,k,w]+=x
    return invert(table)


def invert(table):
    # Multiply by exp(u(3-w)). Keep terms through u^4.
    p=defaultdict(F)
    for (d,k,w),m in table.items():
        for i in range(5-k):
            for h in range(i+1):
                p[d,k+i,w+h]+=m*F(comb(i,h)*(-1)**h*3**(i-h),factorial(i))
    for (d,k,w),a in sorted(p.items()):
        if a:
            assert w<=k<=2*d
            print('d,k,w',d,k,w,'coefficient',a)
    return {idx:c for idx,c in p.items() if c}


def summarize(p):
    q=Counter()
    for (d,k,w),a in p.items():
        q[d,w]+=a
    for i in range(3):
        print('on A, short cover',i,[str(q[i,w]) for w in range(5)])
    # Add the long-chord contribution.
    for j,b in enumerate((4,5,3)):
        q[2,j+1]+=b
        q[2,j]-=b
    print('on A, full cover',2,[str(q[2,w]) for w in range(5)])
    assert q[2,0]==F(55,8)
    for name,c in [('A',0),('D',6)]:
        r=q.copy()
        r[2,2]-=c
        for w in range(5):
            r[1,w]+=4*r[0,w]
            r[2,w]+=4*r[1,w]+c*r[0,w]
        for d in range(3):
            assert sum(r[d,w] for w in range(5))==int(d==0)
            shift=[sum(comb(w,h)*r[d,w] for w in range(h,5)) for h in range(5)]
            print('condition',name,d,'w-1',[str(x) for x in shift],
                  'exp(1) times Pr(h=1)',2*r[d,0]+r[d,1])


if __name__=='__main__':
    data=collect()
    if len(sys.argv)==2:
        with open(sys.argv[1],'x') as f:
            for key,c in sorted(data.items()):
                print(*key,c,file=f)
    summarize(recover(data))
