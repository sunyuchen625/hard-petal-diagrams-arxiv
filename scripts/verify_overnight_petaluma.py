"""Check the finite bounds of Theorem 5.1 and the small-size counts in Section 5."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import comb, exp, factorial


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
    if exhaustive and n >= 7:
        assert single == [total//((n-2)*(n-4))]*n
        assert counts['loss']*(n-2)*(n-4)*(n-6) <= n*(n+2)*total
    if exhaustive:
        print(f"{n:3d} / {total:7d}  A,R,R0,loss =",
              *(counts[k] for k in ('A','R','R0','loss')),
              f" short={counts['short']} long={counts['long']} N*loss/A={n*counts['loss']/counts['A']:.6f}")
    return tuple(Fraction(counts[k], total) for k in ('A','R','R0','loss'))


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
        assert raw <= bound <= Fraction(9, n)
        assert bound < Fraction(3*n, (n-2)*(n-6))
    print('[OK] Exact rational bounds for odd N=9..1005 (including <= 9/N). Tail constant 8 attained at m=6.')


def exact_gap_free_prob(n):
    """Exact P(A_n) on uniform cyclic words of length n via inclusion-exclusion."""
    total = Fraction(1)
    for k in range(1, n):
        sk = sum(
            Fraction(n * comb(k - 1, c - 1) * comb(n - k - 1, c - 1) * (2 ** c) * factorial(n - k - 1),
                     c * factorial(n - 1))
            for c in range(1, min(k, n - k) + 1)
        )
        total += (-1) ** k * sk
    total += (-1) ** n * Fraction(2, factorial(n - 1))
    return total


if __name__ == '__main__':
    bounds()
    for n, expected in (
        (5, (Fraction(2, 24), Fraction(2, 24), Fraction(0, 24))),
        (7, (Fraction(46, 720), Fraction(46, 720), Fraction(0, 720))),
        (9, (Fraction(3106, 40320), Fraction(2530, 40320), Fraction(1, 70))),
    ):
        a_prob, r_prob, _, loss_prob = tally(n, ((0,)+q for q in permutations(range(1, n))), True)
        assert (a_prob, r_prob, loss_prob) == expected
        assert exact_gap_free_prob(n) == a_prob
    for p in ((0,6,1,5,2,4,8,10,7,9,3), (0,7,1,6,4,2,9,12,8,10,3,5,11)):
        assert tally(len(p), [p]) == (1,0,0,1)
    for n in (85, 105, 201, 501):
        assert 75 / n < 1 and 84 / n < 1
        a_prob = exact_gap_free_prob(n)
        loss_ub = Fraction(n * (n + 2), (n - 2) * (n - 4) * (n - 6))
        err_a = abs(float(a_prob) - exp(-2))
        assert err_a <= 75 / n
        assert loss_ub <= Fraction(9, n)
        assert err_a + float(loss_ub) <= 84 / n
    print(f'[OK] Exact counts for N=5,7,9 and gap-free probability and loss-bound estimates for N=85,105,201,501 checked. exp(-2)={exp(-2):.7f}.')
