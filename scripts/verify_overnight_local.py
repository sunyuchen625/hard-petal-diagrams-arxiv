"""Two restricted obstructions to shortening a pair of alternating runs.

This does not put a lower bound on the peak of unrestricted paths. The
two intervening pieces P (positive even length) and Q (odd length) remain
outside the height interval occupied by the two runs A and B.
"""
from itertools import permutations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("This verification requires assertions.")
folder = Path(__file__).parent
moves = run_path(str(folder/'verify_overnight_manuscript.py'))
determinant = run_path(str(folder/'verify_overnight_doubling.py'))['determinant']


def interlace(a,b):
    return sum((-1)**(i+j)*(1 if x>y else -1)
               for i,x in enumerate(a) for j,y in enumerate(b))


def insert(a,m,j,flip):
    old=tuple(x+2*(x>=m) for x in a)
    return old[:j]+((m+flip,m+1-flip) if j>=0 else ())+old[j:]


def internal(a,b,p,q):
    """Test ordinary height exchanges whose four marked entries stay inside."""
    n=len(a)+len(b)
    word=(*a,*range(n,n+p),*b,*range(n+p,n+p+q))
    if (p,q)==(2,1):
        word=(*a,n+2,n,*b,n+1)
    for _,x,y in moves['exchanges'](word):
        if y+1>=n:
            continue
        if not p and ({a[-1],b[0]}=={x,y+1} or {a[-1],b[0]}=={x+1,y}):
            continue
        yield x,y


def local(n):
    tests=0
    for word in permutations(range(n)):
        for i in range(2,n,2):
            a,b=word[:i],word[i:]
            u=interlace(a,b)
            assert abs(u)<=len(a)*len(b)//2
            if n<=6:
                for m in range(n+1):
                    for flip in (0,1):
                        for j in range(i+1):
                            assert interlace(insert(a,m,j,flip),insert(b,m,-1,flip))==u
            target=set(internal(a,b,2,1))
            for x,y in target:
                sw={x:x+1,x+1:x,y:y+1,y+1:y}
                assert interlace(tuple(sw.get(t,t) for t in a),tuple(sw.get(t,t) for t in b))==u
            for p,q in [(2,3),(4,1),(4,3)]:
                assert set(internal(a,b,p,q))<=target,(a,b,p,q)
                tests+=1
    print(n,'two-run matching comparisons',tests,flush=True)


def cap(r):
    return (*range(0,4*r,2),4*r+2,4*r,*range(1,4*r+2,2))


def sweep(p):
    n=len(p)
    c=[j*((n+1)//2)%n for j in range(n)]
    result=[]
    for x in range(n):
        j=p.index(x)
        a,b=c[j-1],c[j]
        other=[c[v] for v in range(n)
               if 0<(x-p[v])%n<(p[(v+1)%n]-p[v])%n]
        assert len(other)==2 and a not in other and b not in other
        i=sum(y<a for y in other)
        t=sum(y<b for y in other)
        result.append(tuple(range(i,t,-1)) if a>b else tuple(-k for k in range(i+1,t+1)))
    return result


def packet(r):
    p=cap(r)
    assert abs(interlace(p[:2*r],p[2*r+2:-1]))==2*r
    assert sweep(p)==[(1,),(),(-1,-2),(-2,)]*r+[(-1,),(2,1),(1,)]
    shifted=tuple((x-4*r)%len(p) for x in p)
    rotated=moves['cut'](shifted,2)
    assert rotated==(2,0,*range(4,4*r+3,2),*range(1,4*r+2,2))
    assert sum(sweep(rotated),())==(-1,2,1,1)+(-2,)*(2*r)
    assert determinant(p)==6*r-1
    if r<4:
        assert 2*(r*r//4)<2*r
    else:
        # C alone cannot eliminate these lengths. Construct equality.
        z=int(r%2)
        k=r//2
        ap=(0,1+z); an=(2+z+k,3+z+k)
        bp=((1,) if z else ())+tuple(range(2+z,2+z+k))+tuple(range(4+z+k,r+2))
        bn=tuple(range(r+2,2*r))
        A=tuple(u for pair in zip(ap,an) for u in pair)
        B=tuple(u for pair in zip(bp,bn) for u in pair)
        assert sorted(A+B)==list(range(2*r)) and abs(interlace(A,B))==2*r


if __name__=='__main__':
    # An empty first separator can split an indispensable pair on the
    # occupied side, even if that pair is not one of the marked edges.
    A, B=(0,1,6,3),(4,2,5,7)
    assert (1,5) in set(internal(A,B,0,1))
    assert (1,5) not in set(internal(A,B,2,1))
    for r in range(1,41):
        packet(r)
    print('r=1..40. Two cuts of the auxiliary three-braid and Fox minors verified.',flush=True)
    for n in (4,6,8):
        local(n)
    print('[OK] Local invariant and transfer to a different exterior. No global peak claim.')
