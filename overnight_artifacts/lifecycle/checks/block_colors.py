"""Alternative exchange test by cyclic coloured runs, with all possible
holes recovered. Use this as a check on the matching argument in Lemma 4.2.
"""
from collections import Counter
from math import comb, factorial
from itertools import permutations, groupby
from runpy import run_path

if not __debug__:
    raise SystemExit('Assertions required')

api = run_path('scripts/verify_overnight_petaluma.py')
op = run_path('scripts/verify_overnight_inflation.py')
witnesses, definition = api['witnesses'], api['definition']
gap_free, inflate = op['gap_free'], op['inflate']


def colors(p,x,r):
    # After the height cut, x=0 and the second block starts at r+2.
    n=len(p)
    def tag(z):
        if z in (0,r+3): return 'A'
        if z in (1,r+2): return 'B'
        return 'X' if 1<z<r+2 else 'Y'
    return ''.join(tag((a-x)%n) for a in p)


def mask(c):
    i=next(j for j in range(len(c)) if c[j-1]!=c[j])
    runs=groupby(range(i,i+len(c)),key=lambda j:c[j%len(c)])
    odd=[v for _,g in runs if len(v:=list(g))%2]
    if len(odd)!=1: return 0
    assert c[odd[0][0]%len(c)] in 'XY'
    return sum(1<<(j%len(c)) for j in odd[0][::2])


def all_keys(p):
    n=len(p)
    return {(x,r):m for x in range(n) for r in range((n-5)//2+1)
            if (m:=mask(colors(p,x,r)))}


def predicted(n,r):
    # Start at the first A. The two B's also form one block.
    # Arrange BB and h unlabelled X-pairs. In the h+2 gaps allocate
    # j Y-pairs. Choose which gap takes the odd Y, then its possible
    # holes. X and Y here denote the even and odd ordinary colours.
    h,j=(r//2,(n-4-r)//2) if r%2==0 else ((n-4-r)//2,r//2)
    w=4*factorial(2*h)*factorial(2*j+1)*(h+1)*(h+2)
    return w*comb(j+h+1,h+1), w*comb(j+h+2,h+2)


def tested(p,keys,holes):
    ref={(x,r):m for x,r,m in witnesses(p)}
    actual=all_keys(p)
    assert actual==ref
    assert actual==definition(p)[0]
    keys.update(actual.keys())
    holes.update({key:m.bit_count() for key,m in actual.items()})
    return len(ref),sum(m.bit_count() for m in ref.values())


def boundary_cases():
    q=(0,2,4,1,3)
    assert gap_free(q) and not all_keys(q)
    p=(0,6,1,5,2,4,7,9,3,10,8)
    y=inflate(q,0,p[5:]+p[:5])
    assert colors(p,0,3)=='AABBXXYYXYY'
    assert mask(colors(p,0,3))==1<<8
    assert gap_free(p) and gap_free(y)
    assert list(witnesses(p)) and not mask(colors(y,0,3))
    assert not list(witnesses(y)) and not all_keys(y)
    print('An exchange broken by an intervening block',p,y,all_keys(p),all_keys(y))
    w=(0,4,1,3,5,7,2,8,6)
    assert gap_free(w) and colors(w,0,1)=='AABBYYXYY'
    assert all_keys(w)[(0,1)]==1<<6
    h=w[1:]+w[:1]
    assert sum(len(list(g))%2 for _,g in groupby(colors(h,0,1)))==3
    assert mask(colors(h,0,1))==1<<5
    cyc=tuple((x-1)%9 for x in w)
    orbit,direct=definition(cyc)
    assert (8,1) in orbit and (8,1) not in direct
    z=inflate(q,0,w)
    assert gap_free(z) and mask(colors(z,0,1))
    switched=tuple({0:1,1:0,3:4,4:3}.get(i,i) for i in z)
    assert not gap_free(switched)
    assert any(x==0 and r==1 for x,r,_ in witnesses(z))
    print('Gap-free alone fails to propagate',z,switched)
    merged=colors((0,4,1,3,5,2,6),0,1)
    assert not mask(merged) and mask(merged.replace('Y','X'))
    assert mask(colors((0,3,1,2,4,5,6),0,0))==80
    print('[OK] Wrapping, invalid induction, failed converse, merged-side and basepoint controls')


if __name__=='__main__':
    boundary_cases()
    for n in (5,7,9):
        totals=Counter()
        keys,holes=Counter(),Counter()
        for tail in permutations(range(1,n)):
            x,b=tested((0,)+tail,keys,holes)
            totals.update(words=1,exchanges=x,bases=b)
        for r in range((n-5)//2+1):
            for x in range(n):
                assert (keys[x,r],holes[x,r])==predicted(n,r)
        assert totals==Counter(words=factorial(n-1),exchanges={5:40,7:1008,9:44064}[n],
                               bases={5:40,7:1344,9:72576}[n])
        print(n,dict(totals),'direct, masks, runs and exact counts per key agree',flush=True)
    print('[OK] All cyclic words through nine petals, all height-block pairs, exact sets of allowed basepoints.')
