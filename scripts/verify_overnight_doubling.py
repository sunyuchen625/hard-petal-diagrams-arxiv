"""Check doubling-word paths and prefixes with the defining pairs of each exchange."""
import re


def linear(n):
    return tuple(2*i % n for i in range(n))


def replay(p, instructions, cap):
    assert len(p) <= cap
    for step in instructions.split():
        n = len(p)
        args = list(map(int, re.findall(r'\d+', step)))
        if step.startswith('I'):
            j, m = args
            assert j <= n and m <= n
            pair = (m, m+1) if step[1] == '+' else (m+1, m)
            v = tuple(x+2 if x >= m else x for x in p)
            p = v[:j]+pair+v[j:]
        elif step.startswith('X'):
            h, x, y = args
            assert max(h, x, y) < n
            # Choose a height cut missing both successor edges.
            r = int(n-1 in (x, y))
            m, w = sorted(((x+r) % n, (y+r) % n))
            assert m+2 <= w < n-1
            b = p.index(h)
            v = tuple((a+r) % n for a in p[b+1:]+p[:b])
            pairs = {tuple(sorted(e)) for e in zip(v[::2], v[1::2])}
            assert (m, w+1) in pairs and (m+1, w) in pairs
            assert all((m+1 < a < w) == (m+1 < c < w) for a, c in pairs)
            swap = {m:m+1, m+1:m, w:w+1, w+1:w}
            p = tuple((swap.get(a, a)-r) % n for a in ((z+r) % n for z in p))
        elif step == 'R':
            p = tuple((x+1) % n for x in p)
        else:
            m, = args
            assert step == f'D{m}' and m+1 < n
            assert (p.index(m)-p.index(m+1)) % n in (1, n-1)
            p = tuple(a-2 if a > m+1 else a for a in p if a not in (m, m+1))
        assert len(p) <= cap and len(p) % 2 == 1 and sorted(p) == list(range(len(p)))
        j = p.index(0)
        p = p[j:]+p[:j]
    return p


def determinant(p):
    """Fox coloring matrix on grid columns, evaluated by fraction-free elimination."""
    n = len(p)
    y = [p[2*i % n] for i in range(n)]
    z = [p[(2*i+1) % n] for i in range(n)]
    rows = []
    for i in range(n-1):
        end = (i+(n+1)//2) % n
        v = [0]*n
        v[i] = 1
        direction = 1 if end > i else -1
        sign = 1
        for j in range(i+direction, end, direction):
            if (z[i]-y[j])*(z[i]-z[j]) < 0:
                v[j] = -2*sign
                sign = -sign
        v[end] = -sign
        rows.append(v[:-1])
    prev = 1
    for i in range(n-2):
        j = next(j for j in range(i, n-1) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i]
        for j in range(i+1, n-1):
            row = rows[j]
            if row[i] or pivot[i] != prev:
                for h in range(i+1, n-1):
                    row[h], rem = divmod(row[h]*pivot[i]-row[i]*pivot[h], prev)
                    assert not rem
        prev = pivot[i]
    return abs(rows[-1][-1])


def check(k):
    cap = 4*k+5
    a = linear(4*k+3)
    b = linear(4*k+1)
    u = replay(a, f'I-({2*k+2},0) X(0,1,{4*k+3}) D{4*k+2} D{4*k+1}', cap)
    assert u == (0, *range(3, 4*k, 2), 1, *range(4, 4*k+1, 2), 2)
    v = b
    if k >= 2:
        v = replay(b, f'I-(0,2) I-({2*k+1},3) X(6,4,{4*k+3}) D{4*k+2} D{4*k+1}', cap)
        assert v == (0, *range(6, 4*k+1, 2), 5, 3, 1, *range(7, 4*k, 2), 4, 2)
        u = replay(u, f'I-({2*k+3},3) X(6,4,7) D8 D6', cap)
        assert u == (0, 4, *range(7, 4*k-1, 2), 1, 5, 3, *range(6, 4*k, 2), 2)
    if k >= 3:
        u = replay(u, 'I-(4,6) X(9,7,10) D9 D9', cap)
        assert u == (0, 4, 8, 6, *range(9, 4*k-3, 2), 1, 5, 3, 7, *range(10, 4*k-2, 2), 2)
    if k == 2:
        v = replay(b, 'I-(0,2) I+(6,1) X(2,0,3) X(6,4,11) D10 D9 D3', cap)
    if k == 3:
        v = replay(v, 'I+(12,4) X(5,3,6) X(8,6,13) D12 D11 I+(5,2) X(2,0,3) '
                      'X(12,0,10) D11 I+(2,2) X(0,1,11) D10 R D0', cap)
    assert all(determinant(w) == 2*k+1 for w in (a, b, u, v))
    target = 2*k+3
    if k <= 3:
        assert len(u) == len(v) == target
    else:
        assert (len(u)-target, len(v)-target) == (2*k-6, 2*k-2)


if __name__ == '__main__':
    for k in range(1, 41):
        check(k)
    print('[OK] L_(4k+3), L_(4k+1), k=1..40: every prefix move, cap 4k+5, 160 Fox minors.')
    print('[OK] Both endpoints have 2k+3 petals for k=1..3. For k=4..40 these are prefixes only.')
