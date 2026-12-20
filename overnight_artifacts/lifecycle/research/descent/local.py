"""Exact local counts for the exchange and exit expansions.

Ordinary edges have no base. Marked pairs prescribe a height whose
consecutive matching must contain that pair. Cyclic indices in this
program are positions unless a height is explicitly indicated.
"""
from collections import Counter,defaultdict,deque
from fractions import Fraction as F
from itertools import combinations,permutations,product
from math import comb,factorial,prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

if not __debug__:
    raise SystemExit('Assertions required.')
here=Path(__file__).resolve().parent
cases={}
patterns=[]


def E(x=0):
    return ((x,x+4,x+2),(x+1,x+3,x+2))


def T(x=0):
    return E(x)+((x-1,x+5,x+2),)


triggers=((0,2,None),(2,4,None),(-1,1,None),(3,5,None))


def arrange(edges):
    values=sorted({h for triple in edges for h in triple if h is not None})
    s=len(values)
    pairs=[(values.index(x),values.index(y),-1 if b is None else values.index(b))
           for x,y,b in edges]
    assert all(x<y and b not in (x,y) for x,y,b in pairs)
    assert len({(x,y) for x,y,_ in pairs})==len(pairs)
    return values,pairs


def paths(s,edges):
    adj=[[] for _ in range(s)]
    for x,y,_ in edges:
        adj[x].append(y)
        adj[y].append(x)
    if any(len(row)>2 for row in adj):return []
    out=[]
    seen=set()
    for i in range(s):
        if i in seen or len(adj[i])>1:continue
        path=[]
        v=i
        while True:
            path.append(v)
            seen.add(v)
            step=[a for a in adj[v] if a not in seen]
            if not step:break
            v,=step
        out.append(tuple(path))
    return out if len(seen)==s else []


def gaps(s,edges):
    blocks=paths(s,edges)
    result=Counter()
    if not blocks:return result
    g=len(blocks)
    assert g==s-len(edges)
    # The parity of the final gap is forced by the odd size.
    bits=[t for t in product((0,1),repeat=g) if (s+sum(t))%2]
    for orientation in product(*[sorted({p,p[::-1]}) for p in blocks]):
        for rest in permutations(orientation[1:]):
            rows=(orientation[0],)+rest
            for t in bits:
                n=s+sum(t)
                pos=[None]*s
                start=0
                for row,h in zip(rows,t,strict=True):
                    for i,x in enumerate(row):pos[x]=start+i
                    start+=len(row)+h
                assert start==n
                # A marked pair must start an odd distance after its own base.
                if all(b<0 or (min(pos[x],pos[y])-pos[b])%n%2 for x,y,b in edges):
                    result[sum(t)]+=1
    return result


def count(edges):
    if edges in cases:return cases[edges]
    labels,pairs=arrange(edges)
    s=len(labels)
    g=s-len(pairs)
    weights=gaps(s,pairs)
    a=b=F(0)
    for h,m in weights.items():
        w=F(m,2**(g-1)*factorial(g-1))
        a+=w
        b+=w*((g-1)*(g-s-h)+s*(s-1)//2)
    cases[edges]=(a,b,dict(sorted(weights.items())))
    patterns.append((s,pairs,weights))
    return cases[edges]


def condition(edges):
    # The initial graph does not prescribe any unit edges.
    values,_=arrange(edges)
    assert all(y!=x+1 for x,y,_ in edges)
    a,b,w=count(edges)
    assert a>0
    candidates=sorted({x+d for x in values for d in (-1,0)})
    unit=[count(edges+((x,x+1,None),))[0]/a for x in candidates]
    components=sum(x-1 not in values for x in values)
    joins=len(values)-len(edges)
    c=-4+2*components+2*joins-sum(unit)
    print('Conditional',edges,'leading',a,'next',b,
          'incident',','.join(map(str,unit)),'A relative',c)
    return a,b,unit,c


def test_markers():
    assert condition(E())[3]==-4
    near=F(0)
    for s,k in enumerate((1,F(1,2),F(1,3),F(1,2),1,1,1),1):
        a,b,w=count(E()+E(s))
        print('Pair distance',s,'gap counts',w,'leading',a,'next',b)
        assert a==k
        if s<=4:near+=a
        else:assert b==16
    assert near==F(7,3)
    a,b,u,c=condition(E()+E(7))
    assert c==-4 and b+a*c==12
    double=near+(b+a*c-9*a)/2
    assert double==F(23,6)
    return double


def test_exits():
    one=two=F(0)
    for i,t in enumerate(triggers):
        a,b,u,c=condition(E()+(t,))
        assert (a,b,c)==((2,14,-2) if i<2 else (1,7,-1))
        one+=a
        two+=b+a*c
    assert (one,two)==(6,32)
    for i,j in combinations(range(4),2):
        a=count(E()+(triggers[i],triggers[j]))[0]
        print('Double trigger',i,j,'weight',a)
        assert a==(0 if j==1 else 1 if i==2 else 2)
        two-=a
    assert two==23
    duplicate=F(0)
    for s in range(1,8):
        fixed=E()+E(s)
        edges={p[:2] for p in fixed}
        hit1=any(t[:2] in edges for t in triggers)
        hit2=any((x+s,y+s) in edges for x,y,_ in triggers)
        assert (hit1 and hit2)==(s in (1,2))
        if hit1 and hit2:duplicate+=count(fixed)[0]
    assert duplicate==F(3,2)
    return two-duplicate


def star(t):
    return {(-r,r) for r in range(1,t+1)}


def change(pair,h,r):
    perm={}
    for sign in (-1,1):
        x=h+sign*r
        perm[x]=x+sign
        perm[x+sign]=x
    return tuple(sorted(perm.get(v,v) for v in pair))


def first_exit(fixed):
    return any(abs(x-y)==1 for x,y in fixed)


def marked(fixed):
    # Necessary edge sets only. This is an overestimate, since it ignores bases.
    return {x+2 for x,y in fixed if y-x==4 and (x+1,y-1) in fixed}


def check_near():
    for d in range(1,5):
        fixed={v[:2] for v in E()+E(d)}
        assert marked(fixed)=={2,d+2}
        for h in marked(fixed):
            after={change(x,h,1) for x in fixed}
            assert first_exit(after)==(d<=2)
            if d>=3:
                assert marked(after)=={h}
                assert not any(y-x==6 for x,y in after)
                assert {change(x,h,1) for x in after}==fixed
    print('On the four specified edges only: offsets 1,2 exit on either move; 3,4 return on either arm.')


def test_triple():
    fixed=star(3)
    extra=defaultdict(list)
    # In a three-pair interval the only additional edge that can become
    # a unit must have both ends within distance four of the centre.
    for edge in combinations(range(-4,5),2):
        if edge in fixed or first_exit([edge]):continue
        start=(edge,())
        seen={edge}
        q=deque([start])
        while q:
            pair,moves=q.popleft()
            if first_exit([pair]):
                extra[moves].append(edge)
                break
            for r in (1,2):
                after=change(pair,0,r)
                if after not in seen:
                    seen.add(after)
                    q.append((after,moves+(r,)))
    assert extra=={(1,):[(-3,-1),(-2,0),(0,2),(1,3)],
                   (2,):[(-4,-2),(2,4)],
                   (2,1):[(-3,0),(0,3)],
                   (1,2):[(-4,-1),(1,4)]}
    immediate=delayed=F(0)
    for moves,edges in sorted(extra.items()):
        if moves==(1,):continue
        parts=[count(T(-2)+((a,b,None),))[0] for a,b in edges]
        print('Extra exits',moves,edges,'weights',','.join(map(str,parts)))
        if len(moves)==1:immediate+=sum(parts)
        else:delayed+=sum(parts)
    assert (immediate,delayed)==(2,6)
    return immediate,delayed


def matchings(row):
    if not row:
        yield ()
        return
    for j in range(1,len(row)):
        for other in matchings(row[1:j]+row[j+1:]):
            yield ((row[0],row[j]),)+other



def unmarked_bases():
    # Count positions first, without requiring a particular interior matching.
    # The fixed first distinguished pair starts at position zero in either order.
    for n in range(15,26,2):
        m=(n-5)//2
        def exact(q):
            return F(2*(q+2)*comb(m,q),(n-1)*(n-2)*comb(2*m+1,2*q))
        def denom(s):
            return prod(range(n-s+1,n))
        success=incidences=0
        for j,k,l in combinations(range(2,n-1),3):
            if min(k-j,l-k)<2:continue
            starts=(0,j,k,l)
            count=sum(all((x-b)%n%2 for x in starts) for b in range(2,n))
            # A base at an endpoint is automatically excluded here. In
            # particular the distance from the second endpoint is even.
            if count:
                success+=1
                incidences+=count
        assert success==4*comb((n-9)//2+3,3)
        assert F(3*16*6*success,denom(8))==exact(2)
        assert F(incidences,success)==F(m+2,4)
        success=incidences=0
        for j in range(2,n-1):
            open_slots=[i for i in range(2,n) if i!=j and i!=j+1]
            base={b for b in open_slots if (n-b)%2 and (j-b)%n%2}
            for inner in combinations(open_slots,5):
                count=0
                for b in inner:
                    if b not in base:continue
                    if all(x==b or ((x+1 if (x-b)%n%2 else x-1)%n) in inner for x in inner):
                        count+=1
                if count:
                    success+=1
                    incidences+=count
        assert F(4*factorial(5)*success,denom(9))==exact(m-2)
        assert F(4*factorial(5)*incidences,denom(9))==F(15,prod(n-2*i for i in range(1,5)))
        assert F(success,incidences)==F(m,m+2)
        print('At',n,'a=4 and 5 agree by all bases. For 5, words/marks =',F(success,incidences))


def long_cases():
    all_long=avoiding=new=F(0)
    for a in (4,5):
        fixed=((0,a+3),(1,a+2))
        group=Counter()
        for centre in ([None] if a==4 else range(2,7)):
            for internal in matchings([x for x in range(2,a+2) if x!=centre]):
                chosen=fixed+internal
                supp=tuple((x,y,centre) for x,y in chosen)
                total,b,w=count(supp)
                weight=total
                if centre is None:
                    # All four gaps are exterior. Exactly one of them must be odd.
                    assert total==16 and w[1]==w[3]
                    weight=total*F(w[1],sum(w.values()))
                assert weight==(8 if a==4 else 1)
                all_long+=weight
                if first_exit(chosen):
                    group['unit']+=1
                    continue
                avoiding+=weight
                if marked(chosen):
                    assert (a,centre,internal)==(5,4,((2,6),(3,5)))
                    group['old']+=1
                else:
                    new+=weight
                    group['new']+=1
        print('Long range',a,dict(group))
    assert (all_long,avoiding,new)==(39,14,13)
    return new


def slot_test():
    # Complete comparison of the polynomial numerators. No fitted constants.
    req=[]
    expected=[]
    for idx,(s,pairs,w) in enumerate(patterns):
        req.append(f'{idx} {s} {len(pairs)}')
        req.extend(f'{x} {y} {b}' for x,y,b in pairs)
        g=s-len(pairs)
        assert g-1<9
        for n in range(17,34,2):
            ways=0
            for h,m in w.items():
                assert (n-s-h)%2==0
                if n>=s+h:ways+=m*comb((n-s-h)//2+g-1,g-1)
            expected.append(f'{idx} {n} {ways}')
    with TemporaryDirectory() as tmp:
        binary=Path(tmp)/'slots'
        subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-Werror','-pedantic','-O3',
                        str(here/'slots.cpp'),'-o',str(binary)],check=True)
        output=subprocess.check_output([str(binary)],text=True,input='\n'.join(req)+'\n')
    lines=output.splitlines()
    assert len(lines)==len(expected)
    for a,b in zip(lines,expected,strict=True):
        assert a==b,(a,b)
    print('Matched',len(patterns),'patterns and',len(expected),'literal slot counts at N=17..33.')


def examples():
    def good(p,x):
        n=len(p)
        pivot=p.index((x+2)%n)
        return all(any({p[(pivot+j)%n],p[(pivot+j+1)%n]}=={a%n,b%n}
                   for j in range(1,n,2)) for a,b,_ in E(x))
    for p,s in [((2,4,0,7,10,3,1,5,8,11,6,9,12),1),
                ((2,0,4,7,10,1,3,5,8,11,9,12,6),2)]:
        assert sorted(p)==list(range(13))
        actual={frozenset((h,p[j-1])) for j,h in enumerate(p)}
        assert all(abs(x-y) not in (1,12) for x,y in actual)
        assert all(frozenset((a,b)) in actual for a,b,_ in E()+E(s))
        assert good(p,0) and not good(p,s)
    assert good((2,4,0,7,10,1,3,5,8,11,9,12,6),2)
    print('Two near-pair failures caused by base parity reproduced.')


def main():
    double=test_markers()
    print('Marked pair corrections',double)
    short=test_exits()
    immediate,delayed=test_triple()
    check_near()
    examples()
    unmarked_bases()
    extra=long_cases()
    slot_test()
    ab=-1-double+F(1,6)+extra
    d=short+immediate+delayed
    assert (ab,F(20,3)-ab)==(F(25,3),F(-5,3))
    assert (short,short+immediate,d,F(20,3)-d)==(F(43,2),F(47,2),F(59,2),F(-137,6))
    print('Combined cubic coefficients in units of exp(-2).')
    print('AB',ab,'R',F(20,3)-ab,'short exit',short,'one move',short+immediate,
          'delayed',delayed,'eventual exit',d,'D',F(20,3)-d)
    print('[OK] Local patterns, overlaps and exits.')


if __name__=='__main__':
    main()
