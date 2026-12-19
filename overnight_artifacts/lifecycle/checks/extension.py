"""Independent checks of S3. Build the ribbon by polygons, without an
opposite-edge table. Intersect rational cylinder rays with the top face
and compare the extension with homogeneous formulas in the square chart.
Run with python3 -I. No assumption about the realization in S^2 or S^3.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit('Assertions required')


def ribbon(m, positive):
    darts = list(product(range(2*m), (False, True)))
    mate, turn = {}, {}
    for j, out in darts:
        mate[j, out] = ((j + (1 if out else -1)) % (2*m), not out)
    for j in range(m):
        over, under = (j, j+m) if (j%2 == 0) == positive else (j+m, j)
        cycle = [(over, True), (under, True), (over, False), (under, False)]
        if not positive:
            cycle.reverse()
        turn.update(zip(cycle, cycle[1:] + cycle[:1]))
    # In absolute visit numbers the other passage at a crossing is m later.
    for j,out in darts:
        target = ((j+(1 if out else -1)+m)%(2*m), out if j%2==0 else not out)
        assert turn[mate[j,out]] == target
    cycles = []
    unused = set(darts)
    while unused:
        start = min(unused)
        d = start
        boundary = []
        while True:
            unused.remove(d)
            boundary.append(d)
            d = turn[mate[d]]
            if d == start:
                break
        cycles.append(boundary)
    assert sorted(map(len, cycles)) == sorted([m]*2+[2]*m)
    assert len(cycles) == m+2
    long_faces = {frozenset((j,o) for j in range(0,2*m,2)) for o in (False,True)}
    bigons = {frozenset(((j,True),((j+1+m)%(2*m),False))) for j in range(1,2*m,2)}
    assert {frozenset(c) for c in cycles} == long_faces|bigons
    for f in cycles:
        long = [((j<m) == ((j%m)%2==0)) for j,_ in f]
        assert all(long) or not any(long)
        if all(long):
            assert len(f) == m and len(set(o for _,o in f)) == 1
        else:
            assert len(f) == 2 and {o for _,o in f} == {False,True}

    triangles = []
    def polygon(center, boundary):
        for u,v in zip(boundary, boundary[1:] + boundary[:1]):
            triangles.append((center,u,v))

    # Tag the three points of each port by the transverse coordinate
    # relative to the direction of traversal (not away from the crossing).
    def port(d, rel):
        return ('p', d[0], d[1], rel if d[1] else -rel)
    def joint(d, rel):
        return ('e', (d if d[1] else mate[d])[0], rel if d[1] else -rel)
    for i in range(m):
        a = (i,True)
        pts = []
        for _ in range(4):
            pts.extend(port(a,c) for c in (-1,0,1))
            a = turn[a]
        polygon(('v',i), pts)
    for d in darts:
        r, z, l = (port(d,c) for c in (-1,0,1))
        u, v, w = (joint(d,c) for c in (-1,0,1))
        fan = [r,u,v,w,l]
        triangles.extend((z,a,b) for a,b in zip(fan,fan[1:]))
    for i,f in enumerate(cycles):
        path = [x for d in f for x in (port(d,-1),joint(d,-1),port(mate[d],1))]
        polygon(('f',i),path[::-1])

    assert len(triangles) == len({frozenset(t) for t in triangles}) == 40*m
    stars = defaultdict(dict)
    ends = set()
    for t in triangles:
        assert len(set(t)) == 3
        for i,u in enumerate(t):
            x,y = t[i-2],t[i-1]
            assert x not in stars[u] and (u,x) not in ends
            stars[u][x] = y
            ends.add((u,x))
    assert len(stars) == 20*m+2
    assert len(ends) == 120*m and all((x,y) in ends for y,x in ends)
    for u,link in stars.items():
        first = v = next(iter(link))
        n = len(link)
        if u[0] == 'v':
            assert n == 12
        if u[0] == 'p':
            assert n == (6 if u[-1]==0 else 5)
        if u[0] == 'e':
            assert n == (4 if u[-1]==0 else 6)
        if u[0] == 'f':
            assert n == 3*len(cycles[u[1]])
        for _ in range(n):
            v = link.pop(v)
        assert v == first and not link
    seen = set()
    stack = [triangles[0][0]]
    neighbors = defaultdict(set)
    for u,v in ends:
        neighbors[u].add(v)
    while stack:
        u = stack.pop()
        if u not in seen:
            seen.add(u)
            stack.extend(neighbors[u]-seen)
    assert seen == stars.keys()
    assert len(stars) - len(ends)//2 + len(triangles) == 2
    return len(triangles)


corners = [(F(-1),F(-1)),(F(1),F(-1)),(F(1),F(1)),(F(-1),F(1))]
A, B = (F(0),F(0)), (F(1,3),-F(1,4))
counts = Counter()


def scale(r,p):
    return (r*p[0],r*p[1])


def area(a,b,p):
    return (a[0]-p[0])*(b[1]-p[1]) - (b[0]-p[0])*(a[1]-p[1])


def apply_fan(p,a,b,r):
    # A homogeneous lift. Multiple valid cells must agree, even on edges.
    answers = set()
    for x,y in zip(corners,corners[1:]+corners[:1]):
        x,y = scale(r,x),scale(r,y)
        u = scale(r,a)
        if min(area(x,y,p), area(y,u,p), area(u,x,p)) >= 0:
            c = area(x,y,p)/area(x,y,u)
            answers.add(tuple(t+c*(v-w) for t,v,w in zip(p,scale(r,b),u)))
    assert len(answers)==1
    return answers.pop()


def from_apex(p,t,z,a,b):
    if abs(z)>=2 or t<=F(1,2) or max(map(abs,p))>1:
        return p
    # First boundary hit of the ray from (0,0,1/2). Side hits fix p.
    s = max(F(0),abs(z)-1)
    tau = min(t,1-s)
    if tau <= F(1,2):
        return p
    duration = F(1,2)/(tau-F(1,2))
    if any(x and 1/abs(x) < duration for x in p):
        return p
    return scale(1/duration,apply_fan(scale(duration,p),a,b,F(1)))


def via_pieces(p,t,z,a,b):
    r = min(F(1),max(F(0),2*min(t,max(F(0),2-abs(z)))-1))
    # Write p = w*a + (r-w)*q for q on the unit rim. For each of the
    # four facets the quotient below is >= w and one realizes equality.
    w = max(F(0),min((r-e*x)/(1-e*u) for x,u in zip(p,a) for e in (-1,1)))
    return tuple(x+w*(v-u) for x,u,v in zip(p,a,b))


def cylinder():
    grid = {F(i,4) for i in range(-5,6)}
    ts = {F(i,8) for i in range(9)} | {F(2,3),F(1,3)}
    zs = {F(0)} | {sgn*(1+s) for sgn in (-1,1) for s in ts | {F(3,2)}}
    for t,z in product(sorted(ts),sorted(zs)):
        s = abs(z)-1
        points = set(product(grid,repeat=2))
        r = max(F(0),2*min(t,1-max(s,F(0)))-1)
        points.update(scale(r,p) for p in corners + [A,B])
        for p in points:
            q = from_apex(p,t,z,A,B)
            assert q == via_pieces(p,t,z,A,B)
            assert from_apex(q,t,z,B,A) == via_pieces(q,t,z,B,A) == p
            assert from_apex(via_pieces(p,t,z,B,A),t,z,A,B) == p
            counts['points'] += 1
            if p != q:
                counts['moved'] += 1
            if t<=F(1,2) or s>=1 or max(map(abs,p))>=1:
                assert q == p
            if 0<=s<=1:
                assert q==from_apex(p,min(t,1-s),F(0),A,B)
                if t+s==1:
                    assert q==via_pieces(p,t,F(0),A,B)==via_pieces(p,1-s,F(0),A,B)
                    counts['seam'] += 1
            elif t==1 and s<0 and max(map(abs,p))<=1:
                assert q==apply_fan(p,A,B,F(1))
    assert counts['moved']>0 and counts['seam']>0
    # A bad extension without the four square inequalities would also
    # lift 2*x-1 from x>=1, valid on the disk only along the right edge.
    x,r = F(1,4),F(0)
    assert 2*x-r != x and x > r


if __name__ == '__main__':
    total = sum(ribbon(2*k+1,sgn) for k in range(41) for sgn in (False,True))
    print('[OK] ribbon links, directed edges, face partition, both signs, odd m=1..81', total, 'triangles',flush=True)
    assert total == 134480
    cylinder()
    assert dict(counts)==dict(points=33390,seam=2680,moved=630)
    print('[OK] rational rays, homogeneous pieces, forward/inverse, both collars',dict(counts))
