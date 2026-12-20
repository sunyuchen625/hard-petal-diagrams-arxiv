"""Basepoint certificates for a cyclic petal word of odd size at least five.

Use: python3 -I exchange.py 0 8 5 1 10 7 4 2 9 6 3
Indices start at zero. Every edge refers to its first position in the input.
A certificate (b, count) means b, b+2, ..., b+2(count-1) modulo N, in
position coordinates, for the original word. (0,0) is empty. The result
describes one-step choices up to the change of height cut. Deletions include
the cut between N-1 and zero. The minimum cover of an empty graph is empty.
Use max(1, len(a.cover)) for h in the construction of the article.
blockers[i] lists step counts to a previous and a subsequent crossing,
or (0,0) for an edge with an isolating base.
"""
from dataclasses import dataclass, asdict
import json
import sys


@dataclass(frozen=True)
class Move:
    centre: int
    radius: int
    inner: int
    outer: int
    certificate: tuple[int, int]


@dataclass(frozen=True)
class Analysis:
    isolated: list[tuple[int, int]]
    moves: list[Move]
    cover: list[int]
    deletions: list[int]
    blockers: list[tuple[int, int]]


def positions(cert, N):
    b, count = cert
    return ((b+2*i) % N for i in range(count))


def perform(p, move):
    """Apply a current action, rejecting forged or stale descriptors."""
    if (type(move) is not Move or type(move.certificate) is not tuple
            or any(type(x) is not int for x in (move.centre, move.radius,
                move.inner, move.outer, *move.certificate)) or move not in analyse(p).moves):
        raise ValueError("This action is not certified on the current word.")
    N = len(p)
    h, r = move.centre, move.radius
    changes = {}
    for sign in (-1, 1):
        a, b = (h+sign*r) % N, (h+sign*(r+1)) % N
        changes[a], changes[b] = b, a
    return tuple(changes.get(x, x) for x in p)


class _Tree:
    """Range minima or maxima of the opposite endpoints of waiting chords."""

    def __init__(self, N, high):
        self.base = 1 << (N-1).bit_length()
        self.pick = max if high else min
        self.empty = (-1, -1) if high else (N, -1)
        self.data = [self.empty] * (2*self.base)
        # At each height at most two traversal edges can be waiting.
        self.leaves = [[] for _ in range(N)]

    def change(self, x, y, label, insert):
        leaf = self.leaves[x]
        if insert:
            leaf.append((y, label))
        else:
            leaf.remove((y, label))
        i = x+self.base
        self.data[i] = self.pick(leaf, default=self.empty)
        while i > 1:
            i //= 2
            self.data[i] = self.pick(self.data[2*i], self.data[2*i+1])

    def query(self, left, right):
        """Open interval in the ordinary height order."""
        x, y = self.base+left+1, self.base+right
        best = self.empty
        while x < y:
            if x & 1:
                best = self.pick(best, self.data[x])
                x += 1
            if y & 1:
                y -= 1
                best = self.pick(best, self.data[y])
            x //= 2
            y //= 2
        return best


def _first(edges):
    N = len(edges)
    high = _Tree(N, True)
    low = _Tree(N, False)
    answer = [N//2]*N
    for t in range(2*N):
        lo, hi = edges[t % N]
        while True:
            y, j = high.query(lo, hi)
            if y <= hi:
                y, j = low.query(lo, hi)
                if y >= lo:
                    break
            assert j >= 0 and 1 <= t-j < N
            answer[j] = min(N//2, t-j)
            a, b = edges[j]
            assert (a < lo < b < hi) or (lo < a < hi < b)
            high.change(a, b, j, False)
            low.change(b, a, j, False)
        if t < N:
            high.change(lo, hi, t, True)
            low.change(hi, lo, t, True)
    return answer


def _cover(active):
    # Start after a missing edge. On every path take the second vertex
    # of its first edge, then continue past the two edges just met.
    N = len(active)
    if all(active):
        return list(range(0, N, 2))
    start = active.index(False)
    result = []
    i = 1
    while i < N:
        j = (start+i) % N
        if active[j]:
            result.append((j+1) % N)
            i += 2
        else:
            i += 1
    return result


def analyse(p):
    N = len(p)
    if N < 5 or N % 2 == 0 or any(type(x) is not int for x in p) or sorted(p) != list(range(N)):
        raise ValueError("Expected a permutation of 0,...,N-1 with odd N >= 5.")
    pos = [0]*N
    for i, x in enumerate(p):
        pos[x] = i
    n = N//2
    edges = [tuple(sorted((p[2*t % N], p[(2*t+1) % N]))) for t in range(N)]
    fore = _first(edges)
    back = _first(edges[::-1])[::-1]
    cert = [(0, 0)]*N
    blockers = [(0, 0)]*N
    for t in range(N):
        k = fore[t]+back[t]-n
        if k > 0:
            # Start indices s run from t+1-back[t] to t+fore[t]-n.
            cert[2*t % N] = ((2*(t+1-back[t])-1) % N, k)
        else:
            blockers[2*t % N] = (back[t], fore[t])
    moves, deletions = [], []
    for i, a in enumerate(p):
        b = p[(i+1) % N]
        if (b-a) % N in (1, N-1):
            deletions.append(i)
        if not cert[i][1]:
            continue
        h = ((n+1)*(a+b)) % N
        r = min((a-h) % N, (h-a) % N)
        assert 1 <= r <= n
        if r == n:
            continue
        j, k = pos[(h-r-1) % N], pos[(h+r+1) % N]
        if (j-k) % N == 1:
            j, k = k, j
        if (k-j) % N == 1 and cert[j][1]:
            # Every isolating base of the inner edge also isolates
            # the outer edge, provided the latter is bad.
            moves.append(Move(h, r, i, j, cert[i]))
    return Analysis(cert, moves, _cover([bool(c) for b, c in cert]), deletions, blockers)


def verify_blockers(p, blockers, *, every=False):
    """O(N) checker for rigidity, or the all-edge obstruction if every=True.

    blockers[i] is either (0,0) or two step counts to crossing chords.
    Decisions here use no tree search, nearest-neighbour claim or trust
    in any other output field. Inputs are sequences of small integers.
    """
    N = len(p)
    if N < 5 or not N % 2 or len(blockers) != N:
        return False
    where = [-1]*N
    for i, x in enumerate(p):
        if type(x) is not int or not 0 <= x < N or where[x] != -1:
            return False
        where[x] = i
    marked = [False]*N
    for i, row in enumerate(blockers):
        if not isinstance(row, (list, tuple)) or len(row) != 2:
            return False
        a, b = row
        if type(a) is not int or type(b) is not int:
            return False
        if a == b == 0:
            if every:
                return False
            continue
        if a < 1 or b < 1 or a+b > N//2:
            return False
        lo, hi = sorted((p[i], p[(i+1) % N]))
        for j in (i-2*a, i+2*b):
            x, y = sorted((p[j % N], p[(j+1) % N]))
            if not (x < lo < y < hi or lo < x < hi < y):
                return False
        marked[i] = True
    for i, x in enumerate(p):
        y = p[(i+1) % N]
        if abs(x-y) in (1, N-1):
            return False
        if not marked[i]:
            for shift in (-1, 1):
                j, k = where[(x+shift) % N], where[(y-shift) % N]
                if j == i or k == i or j == (i+1) % N or k == (i+1) % N:
                    continue
                if (k+1) % N == j:
                    j, k = k, j
                if (j+1) % N == k and not marked[j]:
                    return False
    return True


if __name__ == '__main__':
    print(json.dumps(asdict(analyse(tuple(map(int, sys.argv[1:])))), indent=2))
