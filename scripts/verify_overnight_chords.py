"""Independent tests of the isolated-chord criterion and the grid braid readout.

Run at the repository root with python3 -I. The matching test, run test and
ordinary-insertion search use different representations. No external packages.
"""
from collections import Counter
from itertools import groupby, permutations
from math import gcd, factorial
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise SystemExit('Please enable assertions.')
assert __debug__
reader = run_path(str(Path(__file__).with_name('verify_overnight_manuscript.py')))
exchanges = reader['exchanges']
orbit = reader['orbit']
witnesses = run_path(str(Path(__file__).with_name('verify_overnight_petaluma.py')))['witnesses']


def isolate(p):
    """Yield an edge and a base height for each isolated chord."""
    for b, h in enumerate(p):
        tail = p[b+1:]+p[:b]
        mate = {u: v for x, y in zip(tail[::2], tail[1::2]) for u, v in ((x,y),(y,x))}
        for x, y in mate.items():
            if x < y and all(x < mate[z] < y for z in range(x+1, y) if z != h):
                yield x, y, h


def printed_runs():
    for key, expected in [('F',(5,3,3,7,3,3,5,3,3)), ('G',(3,3,3,5,3,3,5,3,3))]:
        word = reader[key]
        runs = []
        for j in range(len(word)):
            q = word[j:]+word[:j]
            def side(a):
                return (a-q[0]) % len(word) < (q[1]-q[0]) % len(word)
            runs.append(sum(len(list(t))%2 for _,t in groupby(q[2:],side)))
        assert tuple(runs) == expected and not list(isolate(word))
        for path in ('paper/main.tex','paper/zh/main.tex'):
            assert str(expected).replace(' ','') in Path(path).read_text()
    print('Both printed odd-run lists agree with cyclic intervals and the direct test.')


def by_runs(p):
    for j in range(len(p)):
        q = p[j:]+p[:j]
        lo, hi = sorted(q[:2])
        runs = groupby(lo < x < hi for x in q[2:])
        odd = sum(sum(1 for _ in run) % 2 for _, run in runs)
        assert odd % 2
        if odd == 1:
            yield lo, hi


def construct(p, a, b, h):
    """Rotate the endpoints to 0,d with d>=2, then split the match at d-1."""
    n = len(p)
    if b == a+1:
        a, b = b, a
    d = (b-a) % n
    q = tuple((z-a) % n for z in p)
    base = (h-a) % n
    old = tuple(z+2 if z else z for z in q)
    j = q.index(d-1)
    offset = (j-q.index(base)) % n
    if offset and offset % 2 == 0:
        v = old[:j]+(2,1)+old[j:]
    else:
        v = old[:j+1]+(1,2)+old[j+1:]
    h_new = 2 if not offset else old[q.index(base)]
    assert (h_new,0,d+1) in exchanges(v), (p, a, b, h, v, h_new)
    return v


def construct_fixed(p, a, b, h):
    """Direct construction with no change to either cut before insertion."""
    assert a < b
    m = a+1
    lift = lambda t: t + 2*(t >= m)
    old = tuple(map(lift, p))
    j, base, sign = p.index(h)+1, lift(h), '+'
    if b > m:
        t = p.index(b-1)
        offset = (t-p.index(h)) % len(p)
        if offset and offset % 2 == 0:
            j, sign = t, '-'
        else:
            j = t+1
            if not offset:
                base = m+1
    pair = (m,m+1) if sign == '+' else (m+1,m)
    v = old[:j]+pair+old[j:]
    move = reader['move']
    assert move(p, f'I{sign}_{j},{m}') == reader['cut'](v)
    assert (base,a,b+1) in exchanges(v), (p,a,b,h,v,base)
    assert any(True for _ in witnesses(v))
    move(v, f'X_{base},{a},{b+1}')
    return v


def boundary_examples():
    move, cut = reader['move'], reader['cut']
    p = (0,1,2,3,4)
    v = (1,0,2,3,4,5,6)
    assert move(p,'I-0,0') == cut(v)
    assert move(v,'D2') == cut((1,0,2,3,4)) not in orbit(p)
    assert (6,0,2) in exchanges((0,3,2,1,4,5,6))
    u = (4,0,1,2,3)
    v = (6,0,3,4,5,1,2)
    assert move(u,'I+5,1') == cut(v)
    assert (2,0,5) in exchanges(v)


def insertion_enables(p):
    """All cyclic position gaps and height gaps, allowing a final height rotation."""
    for m in range(len(p)):
        lifted = tuple(v + 2*(v >= m) for v in p)
        for j in range(len(p)):
            for pair in ((m,m+1),(m+1,m)):
                if next(witnesses(lifted[:j]+pair+lifted[j:]), None) is not None:
                    return True
    return False


def direct_orbit_search(p):
    """Original definition, no simultaneous rotation shortcuts."""
    for q in orbit(p):
        for j in range(len(q)):
            for m in range(len(q)+1):
                v = tuple(x+2*(x>=m) for x in q)
                for t in ((m,m+1),(m+1,m)):
                    if next(exchanges(v[:j]+t+v[j:]), None) is not None:
                        return True
    return False


def small(n):
    count = Counter()
    checked = set()
    for q in permutations(range(1,n)):
        p = (0,)+q
        count['all'] += 1
        chords = list(isolate(p))
        assert {(a,b) for a,b,h in chords} == set(by_runs(p))
        for a,b,h in chords:
            construct(p,a,b,h)
            construct_fixed(p,a,b,h)
        assert bool(chords) == insertion_enables(p)
        if n <= 7 or not chords:
            rep = min(orbit(p))
            if rep not in checked:
                assert bool(chords) == direct_orbit_search(p)
                checked.add(rep)
        count['certified'] += not chords
        count['constructions'] += len(chords)
        if not chords:
            assert all((a-b)%n not in (1,n-1) for a,b in zip(p,p[1:]+p[:1]))
            assert not list(witnesses(p))
    assert count['all'] == factorial(n-1)
    print(n, dict(count), 'literal dihedral orbits checked', len(checked), flush=True)
    return count['certified']


def braid(n, s):
    """Actual incoming, outgoing and through rows by scanning wrapped segments."""
    c = [j*((n+1)//2)%n for j in range(n)]
    height = [j*s % n for j in range(n)]
    assert sorted(height)==list(range(n))
    rows = [[] for _ in range(n)]
    for j, a in enumerate(c):
        for d in range(1,s):
            rows[(height[j]+d)%n].append(a)
    cut = sum(height[j-1]>height[j] for j in range(n))
    assert cut==s
    sweeps = Counter()
    for j, r in enumerate(height):
        a,b = c[j-1], c[j]
        levels = rows[r]
        assert len(levels)==s-1 and len({a,b,*levels})==s+1
        assert sorted((v-a)%n for v in levels)==sorted(i*pow(2*s,-1,n)%n for i in range(1,s))
        hits = sorted(v for v in levels if min(a,b)<v<max(a,b))
        if hits:
            assert len(hits)==s-1
            sweeps[1 if b<a else -1] += 1
    return sweeps


def families():
    total = tests = 0
    for s in range(2,13):
        for m in range(1,41):
            for sign in (-1,1):
                n = 2*s*m+sign
                p = tuple(s*i%n for i in range(n))
                assert braid(n,s)=={sign:s*m+sign}
                if n>=5:
                    # Every edge is a translate of the first one.
                    single = p[2:]
                    odd = sum(len(list(v))%2 for _,v in groupby(h<s for h in single))
                    expected = min(s,n-s)==2 and n%4==3
                    assert (odd==1)==expected
                total += 1
    for n in range(5,58,2):
        for s in range(2,n//2+1):
            if gcd(n,s)==1:
                p = tuple(s*j%n for j in range(n))
                assert not list(witnesses(p))
                assert bool(list(by_runs(p)))==(s==2 and n%4==3)
                if n<=23:
                    assert insertion_enables(p)==(s==2 and n%4==3)
                tests += 1
    print('Monochromatic braid cases',total,'coprime stride cases',tests, flush=True)


if __name__ == '__main__':
    printed_runs()
    boundary_examples()
    for n in (5,7,9):
        small(n)
    rng = Random(2612096)
    for n in (11,13,15,17,19,21,23):
        for i in range(70):
            p = tuple(rng.sample(range(n),n))
            for a,b,h in isolate(p):
                construct(p,a,b,h)
                construct_fixed(p,a,b,h)
            assert bool(list(by_runs(p)))==insertion_enables(p)
    families()
    print('[OK] Isolated chords, odd runs, ordinary exchange witnesses and grid sweeps.')
