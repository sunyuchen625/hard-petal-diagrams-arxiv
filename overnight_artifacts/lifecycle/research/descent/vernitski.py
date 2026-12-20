"""Check the two different nine-petal words in Vernitski, §6.1, p. 11.

Source: https://arxiv.org/pdf/2610.01596#page=11
Retain the actual base index. Cuts, insertions and pair names are zero-based.
This test is separate from the article and the two distance-proof manifests.
"""
from pathlib import Path
from itertools import combinations

if not __debug__:
    raise SystemExit("Assertions required.")


def unit(p):
    n = len(p)
    return [(p[i-1], x) for i, x in enumerate(p)
            if (x-p[i-1]) % n in (1, n-1)]


def moves(p):
    """Literal pairing at every base after every change of height cut."""
    n = len(p)
    assert sorted(p) == list(range(n)) and n % 2 == 1
    for c in range(n):
        q = [(x-c) % n for x in p]
        for b in range(n):
            tails = q[b+1:] + q[:b]
            pairs = {frozenset(tails[i:i+2]) for i in range(0, n-1, 2)}
            for a, w in combinations(range(n-1), 2):
                if w-a < 2 or {a, w+1} not in pairs or {a+1, w} not in pairs:
                    continue
                inside = set(range(a+2, w))
                if any(len(pair & inside) == 1 for pair in pairs):
                    continue
                f = {a: a+1, a+1: a, w: w+1, w+1: w}
                yield (c, b, a, w), tuple((f.get(x, x)+c) % n for x in q)


def remove(p, a):
    assert (a, a+1) in unit(p) or (a+1, a) in unit(p)
    return tuple(x-2 if x > a+1 else x for x in p if x not in (a, a+1))


def check():
    p = (0, 2, 5, 3, 8, 1, 7, 4, 6)
    assert unit(p) == [] and list(moves(p)) == []
    print('Initial beta, no unit and no exchange under any cut:', p)
    q = tuple(x+2 if x >= 6 else x for x in p)
    q = q[:2] + (6, 7) + q[2:]
    assert q == (0, 2, 6, 7, 5, 3, 10, 1, 9, 4, 8)
    assert q[2] == 6
    r = dict(moves(q))[0, 2, 4, 7]
    assert r == (0, 2, 6, 8, 4, 3, 10, 1, 9, 5, 7)
    s = remove(r, 3)
    assert s == (0, 2, 4, 6, 8, 1, 7, 3, 5) and not unit(s)
    print('After insertion, exchange and deletion:', s)
    assert s[8] == 5
    # S1 indexes X by base height, not by the zero-based position b.
    assert tuple(zip(s[::2], s[1::2])) == ((0, 2), (4, 6), (8, 1), (7, 3))
    t = dict(moves(s))[0, 8, 3, 6]
    assert t == (0, 2, 3, 7, 8, 1, 6, 4, 5)
    assert remove(t, 2) == (0, 5, 6, 1, 4, 2, 3)
    print('S1 notation: I^+_{2,6}, X_{6,4,7} (b=2), D_3, X_{5,3,6} (b=8), D_2')
    print('After the second exchange, base position 8, height 5:', t, 'units', unit(t))
    table = Path(__file__).resolve().parents[2] / 'logs/descent/distance2/words.tsv'
    starts = [tuple(map(int, line.split())) for line in table.read_text().splitlines()]
    assert len(starts) == len(set(starts)) == 2706
    assert starts[15] == (9, 1, *s) and (9, 1, *p) not in starts
    print('[OK] Line 16 of the exact-distance list contains the intermediate word.')


if __name__ == '__main__':
    check()
