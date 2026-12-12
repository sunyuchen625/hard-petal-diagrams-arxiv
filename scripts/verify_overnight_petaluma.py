"""Independent checks of the short-interval bound and both versions of Table S4."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import comb, exp, factorial
from pathlib import Path
from random import Random
import re


@lru_cache(None)
def bases(n):
    """Bit i of mask j says that edge j,j+1 belongs to the matching at i."""
    return [sum(1 << ((j-1-2*r) % n) for r in range(n//2)) for j in range(n)]


def witnesses(p):
    n = len(p)
    allowed = bases(n)
    pos = [0]*n
    for i, x in enumerate(p):
        pos[x] = i
    edges = list(zip(p, p[1:]+p[:1]))
    for i, (u, v) in enumerate(edges):
        for x, y in ((u, v), (v, u)):
            a = (y-x) % n-3
            if not 0 <= a <= (n-5)//2:
                continue
            j, k = pos[(x+1) % n], pos[(y-1) % n]
            if (k-j) % n != 1:
                if (j-k) % n != 1:
                    continue
                j = k
            mask = allowed[i] & allowed[j]
            for h, (s, t) in enumerate(edges):
                if ((s-x-2) % n < a) != ((t-x-2) % n < a):
                    mask &= ~allowed[h]
            if mask:
                yield x, a, mask


def definition(p):
    """For each height cut, use P_b and the ordinary (nonwrapping) interval."""
    n = len(p)
    orbit, direct = {}, set()
    for r in range(n):
        q = tuple((v+r) % n for v in p)
        for b in range(n):
            t = q[b+1:]+q[:b]
            pairs = {tuple(sorted(pair)) for pair in zip(t[::2], t[1::2])}
            for m, v in pairs:
                if v-m < 3 or (m+1, v-1) not in pairs:
                    continue
                if any((m+1 < c < v-1) != (m+1 < d < v-1) for c, d in pairs):
                    continue
                a = v-m-3
                x, size = (m, a) if 2*a < n-4 else (v-1, n-4-a)
                key = ((x-r) % n, size)
                orbit[key] = orbit.get(key, 0) | (1 << b)
                if not r:
                    direct.add(key)
    return orbit, direct


def tally(n, words, exhaustive=False):
    counts = Counter()
    single = [0]*n
    for p in words:
        counts['total'] += 1
        gaps = [abs(a-b) for a, b in zip(p, p[1:]+p[:1])]
        if 1 in gaps and not exhaustive:
            continue
        a_free = 1 not in gaps and n-1 not in gaps
        matches = {(x, a): mask for x, a, mask in witnesses(p)}
        direct = {(x, a) for x, a in matches if x != n-1 and (x+a+2) % n != n-1}
        if exhaustive:
            assert (matches, direct) == definition(p)
        counts['R0'] += 1 not in gaps and not direct
        starts = 0
        for (x, a), mask in matches.items():
            if a == 1:
                assert mask == 1 << p.index((x+2) % n)
                single[x] += 1
                starts += 1
            if a_free:
                assert a not in (0, 2)
                if a == 3:
                    assert mask == 1 << p.index((x+3) % n)
                    assert matches[((x+1) % n, 1)] == mask
        if a_free:
            counts['A'] += 1
            counts['R'] += not matches
            counts['loss'] += bool(matches)
            counts['short'] += bool(starts)
            counts['multiplicity'] += starts
            counts['pairs'] += comb(starts, 2)
            counts['long'] += any(a >= 4 for x, a in matches)
    total = counts['total']
    assert 0 <= counts['multiplicity']-counts['short'] <= counts['pairs']
    assert 0 <= counts['loss']-counts['short'] <= counts['long']
    if exhaustive:
        assert single == [total//((n-2)*(n-4))]*n
        assert counts['loss']*(n-2)*(n-4)*(n-6) <= n*(n+2)*total
    print(f"{n:3d} / {total:7d}  A,R,R0,loss =",
          *(counts[k] for k in ('A','R','R0','loss')),
          f" short={counts['short']} long={counts['long']} N*loss/P(A)={n*counts['loss']/counts['A']:.6f}")
    return tuple(Fraction(counts[k], total) for k in ('A','R','R0','loss'))


def read_table(path):
    s = path.read_text().split(r'\label{tab:sample}')[1].split(r'\bottomrule')[0]
    rows = {}
    for line in s.splitlines():
        if line[:1].isdigit():
            size, *fields = line.rstrip('\\').split('&')
            n = int(size.split()[0])
            row = (n, len(size.split()) == 2)
            assert row not in rows
            rows[row] = tuple(Fraction(re.sub(r'[\\()]', '', f)) for f in fields)
    return rows


def bounds():
    for m in range(2, 501):
        n = 2*m+5
        f = [Fraction(comb(m, t), comb(2*m, 2*t)) for t in range(m//2+1)]
        tail = sum(f[2:])
        assert tail <= Fraction(8, (n-6)*(n-3))
        if m == 6:
            assert tail == Fraction(8, (n-6)*(n-3))
        weighted = sum(f[a//2]*(a if a % 2 else n-4-a) for a in range(4, m+1))
        raw = Fraction(n, (n-2)*(n-4))*(1 + weighted)
        bound = Fraction(n*(n+2), (n-2)*(n-4)*(n-6))
        assert raw <= bound < Fraction(3*n, (n-2)*(n-6))
    print('[OK] Exact rational bounds for odd N=9..1005. Tail constant 8 attained at m=6.')


if __name__ == '__main__':
    bounds()
    rows = {}
    for n in (7, 9):
        rows[n, True] = tally(n, ((0,)+q for q in permutations(range(1, n))), True)
        assert rows[n, True][3] == (0 if n == 7 else Fraction(1, 70))
    rng = Random(20261126)
    for n in (7, 9, 11, 15, 21, 31, 51, 101):
        def draws():
            for _ in range(50000):
                q = list(range(1, n))
                rng.shuffle(q)
                yield (0,)+tuple(q)
        rows[n, False] = tally(n, draws())
    root = Path(__file__).resolve().parents[1]/'paper'
    for path in (root/'supplement.tex', root/'zh/supplement.tex'):
        assert rows == read_table(path)
    print(f'[OK] Both tables, 2 exact and 8 sampled rows, seed 20261126. exp(-2)={exp(-2):.7f}.')
