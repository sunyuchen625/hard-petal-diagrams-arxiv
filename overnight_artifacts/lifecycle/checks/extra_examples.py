"""Independent diagnostics for the additional Lean proofs.

Run from the repository root. There are no floating point comparisons.
The path examples deliberately include legal but unsafe target words.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import factorial, comb, prod
from runpy import run_path

if not __debug__:
    raise SystemExit('Assertions required.')


def distribution(vertices, marked):
    """Pair the first available vertex with each possible partner."""
    vertices=tuple(vertices)
    assert vertices==tuple(sorted(set(vertices))) and len(vertices)%2==0
    @lru_cache(None)
    def visit(rest):
        if not rest:
            return (1,)
        u, *tail = rest
        row = [0]*(1+len(rest)//2)
        for i,v in enumerate(tail):
            hit = int(u in marked and v == u+1)
            for k,count in enumerate(visit(tuple(tail[:i]+tail[i+1:]))):
                row[k+hit] += count
        return tuple(row)
    result = visit(tuple(vertices))
    visit.cache_clear()
    return result


def matchings():
    tests = 0
    for r in range(2,19,2):
        total = prod(range(1,r,2))
        for n in range(r+1):
            counts = distribution(range(r),range(n-1))
            assert sum(counts)==total
            for j in range(1,r//2+3):
                found=sum(comb(k,j)*c for k,c in enumerate(counts))
                if 2*j>n:
                    assert found==0
                else:
                    assert F(found,total)==F(comb(n-j,j),prod(r-2*i+1 for i in range(1,j+1)))
                tests += 1
            if r==n and r>=4:
                raw=[sum(comb(k,j)*c for k,c in enumerate(counts)) for j in range(5)]
                above=F(sum((-1)**j*z for j,z in enumerate(raw)),total)
                assert above==F(1,3)+F((r-4)*(r-6),24*(r-1)*(r-3))
                assert F(counts[0],total) <= above < F(3,8)
    assert tests==813
    def avoidance(seq,targets):
        row=distribution(seq,targets)
        return F(row[0],sum(row))
    assert avoidance(range(6),range(3))==F(7,15)
    assert avoidance([2,3,5,6],range(2,6))==F(2,3)
    assert avoidance([8,9,11,12,13,14],range(8,14))==F(2,5)
    full4=avoidance(range(9,13),range(9,12))
    assert full4==avoidance(range(2,6),range(2,5))==F(1,3)
    assert F(2,3)*full4==F(2,9) and F(2,5)*full4==F(2,15)
    print('Matching moments including short and empty paths:',tests)
    print('Invalid partial or punctured interval factors: 7/15, 2/3, 2/5.')


def common(p):
    n=len(p)
    return sum((p[i]-p[i-1]) % n in (1,n-1) for i in range(n))


def flip(p):
    d=p.index((p[0]+1)%len(p))
    return d,p[:1]+p[d:0:-1]+p[d+1:]


def reweight():
    for N in (5,7,9):
        dist=Counter()
        oriented=[Counter() for _ in range(N)]
        fixed=[Counter() for _ in range(N)]
        deviations=[Counter() for _ in range(N)]
        for p in permutations(range(N)):
            d,q=flip(p)
            assert d>0 and q[1]==(q[0]+1)%N
            assert q[:1]+q[d:0:-1]+q[d+1:]==p
            x,y=common(p),common(q)
            dist[x]+=1
            fixed[d][x]+=1
            oriented[d][y]+=1
            if d in (1,N-1):
                assert y==x
                continue
            u,v=p[1],p[d+1]
            a=u==(p[0]-1)%N
            b=v==(p[0]+2)%N
            c=(u-v)%N in (1,N-1)
            assert x+1+c==y+a+b
            deviations[d].update({'a':int(a),'b':int(b),'c':int(c)})
        assert not fixed[0] and not oriented[0]
        assert fixed[1]==fixed[-1]
        for i in range(1,N):
            assert oriented[i]==fixed[1]
            assert sum(fixed[i].values())*(N-1)==factorial(N)
            if i not in (1,N-1):
                denominator=sum(fixed[i].values())
                assert [F(deviations[i][key],denominator) for key in 'abc']==[F(t,N-2) for t in (1,1,2)]
        for k in range(N+1):
            assert k*dist[k]==2*N*fixed[1][k]
        assert sum(dist.values())==factorial(N)
        assert dist[0]=={5:10,7:322,9:27954}[N]
        # Alternatively choose j cycle edges in k runs, contract each run.
        total=factorial(N-1)+2*(-1)**N
        for j in range(1,N):
            for k in range(1,min(j,N-j)+1):
                sets=F(N,k)*comb(j-1,k-1)*comb(N-j-1,k-1)
                assert sets.denominator==1
                total+=(-1)**j*sets*2**k*factorial(N-1-j)
        assert total*N==dist[0]
        print('N',N,'all linear permutations',sum(dist.values()),'zero common edges',dist[0])
    for p, expected in (
        ((0,8,1,2,3,4,5,6,7),(2,7,6)),
        ((0,3,1,4,2,5,7,8,6),(2,1,3)),
        ((0,8,7,6,5,4,3,2,1),(8,9,9)),
        ((0,3,2,5,6,7,8,1,4),(7,4,6))
    ):
        d,q=flip(p)
        assert (d,common(p),common(q))==expected
    assert common((0,2,4,6,1,3,7,5,8))==1
    assert F(21**2*23,19*17*15)>2>F(23**2*25,21*19*17)
    print('Orientation, two signs, both endpoints, wrap and N=21,23 passed.')


def paths():
    rules=run_path('scripts/verify_overnight_manuscript.py')
    cut,move,orbit,X=[rules[k] for k in ['cut','move','orbit','exchanges']]
    lift=run_path('scripts/verify_overnight_inflation.py')
    omega,inflate=lift['omega'],lift['inflate']
    p=(2,5,7,0,4,1,3,6,8)
    q=(2,5,7,1,3,0,4,6,8)
    assert move(p,'X2,0,3')==cut(q)
    assert orbit(p)==orbit(q) and len(orbit(p))==18
    assert q==tuple((4-p[-i])%9 for i in range(9))
    shift=lambda a,t:cut(tuple((x+t)%9 for x in a))
    assert orbit(p)=={shift(a,t) for a in (p,q) for t in range(9)}
    directed=set()
    for a,b in ((p,q),(q,p)):
        for t in range(9):
            w=shift(a,t)
            expected=([(t+2,t,t+3)] if t<5 else
                      [((t+2)%9,t-6,t)] if t in (6,7) else [])
            assert list(X(w))==expected
            for h,i,j in expected:
                assert move(w,f'X{h},{i},{j}')==shift(b,t)
                directed.add((w,shift(b,t)))
    assert len(directed)==14 and all((b,a) in directed for a,b in directed)
    # Use all members, not a single orbit representative.
    for a,b in ((p,q),(q,p)):
        images=set()
        for w in orbit(a):
            assert common(w)==0
            for h,i,j in X(w):
                images |= orbit(move(w,f'X{h},{i},{j}'))
        assert images==orbit(b)
    # A genuine short side of length 4. With these whole pairs of
    # slots all seams are safe. Only the two internal matchings matter.
    counts=Counter()
    for s in permutations(range(2,6)):
        for l in permutations((8,9,11,12)):
            w=(10,)+s[:2]+l[:2]+(1,6)+l[2:]+s[2:]+(0,7)
            assert (10,0,6) in X(w)
            good=lambda z:all(abs(a-b)!=1 for a,b in zip(z[::2],z[1::2]))
            assert (common(w)==0)==(good(s) and good(l))
            counts[good(s),good(l)]+=1
    assert sum(counts.values())==576 and counts[True,True]==128
    assert F(128,576)==F(2,9)>F(3,8)**2
    print('N=13 full exchange fibre, no common edge 128/576 > (3/8)^2.')
    host=inflate(omega(9),0,p)
    assert host==p+(10,13,11,16,9,15,12,14)
    assert (2,0,3) in X(host)
    assert move(host,'X2,0,3')==cut(inflate(omega(9),0,q))
    assert move(inflate(omega(9),0,(0,1,2)),'D0')==cut(omega(9))
    print('Safe does not imply rigid. Orbit sizes and union:',
          len(orbit(p)),len(orbit(q)),len(orbit(p)|orbit(q)))
    a=(2,0,4,1,3,5,6)
    b=(2,1,3,0,4,5,6)
    assert move(a,'X2,0,3')==cut(b)
    shifted=lambda row:tuple((x-1)%len(row) for x in row)
    c,d=shifted(a),shifted(b)
    assert (1,3,5) in X(c)
    assert all(move(c,f'X{h},{i},{j}')!=cut(d) for h,i,j in X(c))
    # Counts alone carry no ordering information. This loop is not a
    # counterexample under the length and safety hypotheses of Theorem 1.4.
    r=(2,0,1)
    z=move(r,'I+3,1')
    for op in ('X4,0,2','X4,0,2','D1'):
        z=move(z,op)
    assert z==cut(r) and not list(X(z))
    print('Non-equivariance at the height cut and failure of counts to fix order passed.')
    # Two paths of the same cost from an actual host. The second exchanges
    # twice before its first deletion and has a different middle state.
    mid=[]
    for part in (('D3','X5,3,6'),('X7,5,8','D3')):
        u=omega(9)
        states=[u]
        for op in ('I+2,6','X6,4,7',*part,'D4','D2','D1','D1'):
            u=move(u,op)
            states.append(u)
        assert u==(0,) and max(map(len,states))==11
        assert states[4]==(0,2,3,7,8,1,6,4,5)
        mid.append(states[3])
    assert list(map(len,mid))==[9,11]
    print('Seven inverse exchange pairs. Omega9 paths IXDX and IXXD agree at step 4.')
    tested=0
    for M in range(9,204,2):
        full,heights=lift['reduction'](M)
        for v in ((0,),r,p,q,(3,6,1,4,2,0,5)):
            seq=lift['lift_fixed_cut'](M,v,full,heights)
            N=M+len(v)-1
            assert ''.join(op[0] for op in seq)=='IXDX'+'D'*((N-len(v))//2)
            u=cut(tuple((x-heights[0])%N for x in inflate(omega(M),heights[0],v)))
            def placed():
                assert cut(u,v[0])[:len(v)]==v
            placed()
            alt=u
            t=int(seq[2][1:])
            h,a,b=map(int,seq[3][1:].split(','))
            assert (h,a,b)==(t+2,t,t+3)
            for op in (*seq[:2],f'X{h+2},{a+2},{b+2}',seq[2]):
                alt=move(alt,op)
                assert cut(alt,v[0])[:len(v)]==v
            for i,op in enumerate(seq):
                u=move(u,op)
                placed()
                if i==3:
                    assert u==alt
                assert len(u)==(N+2 if i<2 else N if i<4 else N-2*(i-3))
            assert cut(u,v[0])==v
            tested+=1
    assert tested==490
    print('Fixed-start scripts IXDX with IXXD alternative, block preserved, first below N at 5:',tested)


if __name__=='__main__':
    paths()
    matchings()
    reweight()
    print('[OK] Fixed cuts, matching distributions and the directed switch.')
