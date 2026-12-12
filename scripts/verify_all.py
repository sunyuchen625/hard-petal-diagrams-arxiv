#!/usr/bin/env python3
"""Check petal moves, finite reductions, family formulas and Petaluma samples."""

from collections import deque
import fractions
import itertools
import math
import random

if not __debug__:
    raise SystemExit("Do not run this verifier with python -O; assertions are required.")

# ---------- Core operations ----------

def canon(p):
    N = len(p)
    i = p.index(0)
    return tuple(p[(i + k) % N] for k in range(N))

def rot_height(p, r=1):
    N = len(p)
    return canon(tuple((x + r) % N for x in p))

def sym_word(p):
    N = len(p)
    return canon(tuple(N - 1 - x for x in reversed(p)))

def dihedral_orbit(p):
    N = len(p)
    orb = set()
    for r in range(N):
        q = tuple((x + r) % N for x in p)
        orb.add(canon(q))
        orb.add(canon(tuple(N - 1 - x for x in reversed(q))))
    return orb

def has_T_minus_mod(p):
    N = len(p)
    if N < 3:
        return False
    return any((p[i] - p[(i + 1) % N]) % N in (1, N - 1) for i in range(N))

def T_plus_all_raw(p):
    N = len(p)
    out = set()
    for m in range(N + 1):
        gq = [x if x < m else x + 2 for x in p]
        # The gap after the last entry is also the gap before the first.
        for j in range(N):
            out.add(canon(gq[:j + 1] + [m, m + 1] + gq[j + 1:]))
            out.add(canon(gq[:j + 1] + [m + 1, m] + gq[j + 1:]))
    return out

def T_plus_all_M(p):
    out = set()
    for q in dihedral_orbit(p):
        out |= T_plus_all_raw(q)
    return out

def T_minus_all_M(p):
    out = set()
    for q in dihedral_orbit(p):
        N = len(q)
        for i in range(N):
            a, b = q[i], q[(i + 1) % N]
            if abs(a - b) == 1:
                m = min(a, b)
                rem = [q[k] for k in range(N) if k != i and k != (i + 1) % N]
                rem = [x if x < m else x - 2 for x in rem]
                out.add(canon(rem))
    return out

def T_minus_all_raw(p):
    N = len(p)
    out = set()
    for i in range(N):
        a, b = p[i], p[(i + 1) % N]
        if abs(a - b) == 1:
            m = min(a, b)
            rem = [p[k] for k in range(N) if k != i and k != (i + 1) % N]
            rem = [x if x < m else x - 2 for x in rem]
            out.add(canon(rem))
    return out

def X_moves_single_fast(p):
    """Exact enumeration of all crossing exchanges applicable to p (Theta(N^3) worst-case)."""
    N = len(p)
    n = (N - 1) // 2
    res = set()
    pos = [0] * N
    for idx, val in enumerate(p):
        pos[val] = idx
    for i in range(N):
        a, b = p[i], p[(i + 1) % N]
        lo, hi = (a, b) if a < b else (b, a)
        m, w = lo, hi - 1
        if w < m + 2:
            continue
        p1, p2 = pos[m + 1], pos[w]
        diff_p = (p2 - p1) % N
        if diff_p not in (1, N - 1):
            continue
        j = p1 if diff_p == 1 else p2
        if j == i:
            continue
        d_ij = (j - i) % N
        if d_ij % 2 == 0:
            valid_bs = []
            cur = (j + 2) % N
            while True:
                b_cand = (cur - 1) % N
                if (i - b_cand) % N % 2 == 1 and b_cand not in (i, (i + 1) % N, j, (j + 1) % N):
                    valid_bs.append(b_cand)
                if cur == i:
                    break
                cur = (cur + 1) % N
        else:
            valid_bs = []
            cur = (i + 2) % N
            while True:
                b_cand = (cur - 1) % N
                if (j - b_cand) % N % 2 == 1 and b_cand not in (i, (i + 1) % N, j, (j + 1) % N):
                    valid_bs.append(b_cand)
                if cur == j:
                    break
                cur = (cur + 1) % N
        for b_cand in valid_bs:
            ok = True
            for k in range(n):
                idx1 = (b_cand + 1 + 2 * k) % N
                if idx1 == i or idx1 == j:
                    continue
                u, v = p[idx1], p[(idx1 + 1) % N]
                if (m + 2 <= u <= w - 1) != (m + 2 <= v <= w - 1):
                    ok = False
                    break
            if ok:
                mp = {m: m + 1, m + 1: m, w: w + 1, w + 1: w}
                res.add(canon(tuple(mp.get(x, x) for x in p)))
    return res

def X_moves_single(p):
    N = len(p)
    n = (N - 1) // 2
    res = set()
    for b in range(N):
        pairs = [(p[(b + 1 + 2 * k) % N], p[(b + 2 + 2 * k) % N]) for k in range(n)]
        spairs = [(min(u, v), max(u, v)) for u, v in pairs]
        pset = set(spairs)
        for a1, b1 in spairs:
            m, w = a1, b1 - 1
            if w >= m + 2 and (m + 1, w) in pset:
                if all(((m + 2 <= u <= w - 1) == (m + 2 <= v <= w - 1))
                       for u, v in spairs if (u, v) != (a1, b1) and (u, v) != (m + 1, w)):
                    mp = {m: m + 1, m + 1: m, w: w + 1, w + 1: w}
                    res.add(canon(tuple(mp.get(x, x) for x in p)))
    return res

def has_X_in_rot_orbit(p):
    """Fast check whether any R^r(p) admits an X-move (note S preserves X-existence)."""
    N = len(p)
    for r in range(N):
        q = tuple((x + r) % N for x in p)
        if X_moves_single_fast(q):
            return True
    return False

def is_M_rigid(p):
    if has_T_minus_mod(p):
        return False
    return not has_X_in_rot_orbit(p)

def is_M0_rigid(p):
    """Rigid under {T^+, T^-, X} without R, S."""
    N = len(p)
    if any(abs(p[i] - p[(i + 1) % N]) == 1 for i in range(N)):
        return False
    return len(X_moves_single_fast(p)) == 0

def verify_lean_transcript(start, ops, target=None, max_bound=None, *, expected_insertions=None):
    """Replay the moves and check the endpoint, cap and insertion count when supplied."""
    w = list(start)
    assert max_bound is None or len(w) <= max_bound
    insertions = 0
    for op in ops:
        previous_length = len(w)
        tag = op[0]
        if tag == 'cyc':
            assert op[1] >= 0
            k = op[1] % len(w)
            w = w[k:] + w[:k]
        elif tag == 'rot':
            N = len(w)
            w = [(x + 1) % N for x in w]
        elif tag == 'sym':
            N = len(w)
            w = [N - 1 - x for x in reversed(w)]
        elif tag == 'tPlus':
            _, j, m, rev = op
            assert 0 <= j <= len(w) and 0 <= m <= len(w)
            gw = [x if x < m else x + 2 for x in w]
            ins = [m + 1, m] if rev else [m, m + 1]
            w = gw[:j] + ins + gw[j:]
        elif tag == 'tMinus':
            assert len(w) >= 2 and abs(w[0] - w[1]) == 1
            m = min(w[0], w[1])
            w = [x if x < m else x - 2 for x in w[2:]]
        elif tag == 'xMove':
            _, m, wval = op
            N = len(w)
            assert N % 2 == 1 and 0 <= m and m + 2 <= wval and wval + 1 < N
            pairs = [(w[1 + 2 * k], w[2 + 2 * k]) for k in range((N - 1) // 2)]
            sp = [{u, v} for u, v in pairs]
            assert {m, wval + 1} in sp and {m + 1, wval} in sp
            for u, v in pairs:
                if {u, v} in ({m, wval + 1}, {m + 1, wval}):
                    continue
                assert (m + 2 <= u <= wval - 1) == (m + 2 <= v <= wval - 1)
            mp = {m: m + 1, m + 1: m, wval: wval + 1, wval + 1: wval}
            w = [mp.get(x, x) for x in w]
        else:
            raise ValueError(f"Unknown op {op}")
        insertions += len(w) > previous_length
        if max_bound is not None:
            assert len(w) <= max_bound, f"Exceeded bound {max_bound}: {len(w)}"
    if expected_insertions is not None:
        assert insertions == expected_insertions, (insertions, expected_insertions)
    result = tuple(w)
    if target is not None:
        assert result == tuple(target), f"Transcript ended at {result}, expected {tuple(target)}"
    return result

# ---------- 1. Check fast X vs naive X ----------
random.seed(1)
for N in [7, 9, 11, 13]:
    for _ in range(100):
        arr = list(range(1, N))
        random.shuffle(arr)
        p = (0,) + tuple(arr)
        assert X_moves_single(p) == X_moves_single_fast(p), f"Mismatch on {p}"
print("[OK] Fast X-move finder matches exact definition on 400 random words.")

# ---------- 2. Theorem 1.1: 1-step super-rigidity of gamma ----------
gamma = (0, 2, 4, 7, 3, 8, 6, 1, 5)
assert is_M_rigid(gamma)
s0_gamma = dihedral_orbit(gamma)
assert len(s0_gamma) == 18
tp_gamma = T_plus_all_M(gamma)
assert len(tp_gamma) == 2916
s1_tilde_gamma = {q for y in tp_gamma for q in dihedral_orbit(y)}
assert len(s1_tilde_gamma) == 3168
x_count_on_tp = sum(1 for y in tp_gamma if X_moves_single_fast(y))
x_count_on_tilde = sum(1 for w in s1_tilde_gamma if X_moves_single_fast(w))
assert x_count_on_tp == 0 and x_count_on_tilde == 0
for w in s1_tilde_gamma:
    assert T_minus_all_raw(w).issubset(s0_gamma), "T- left S0!"
# Exhaustive check of the insertion-deletion lemma, exact height-rotation return formula on all 1980 (j,m,rev,r) cases of gamma
s0_gamma_0 = gamma
for j in range(9):
    for m in range(10):
        for rev in (False, True):
            gw = [x if x < m else x + 2 for x in s0_gamma_0]
            y_tp = gw[:j] + ([m + 1, m] if rev else [m, m + 1]) + gw[j:]
            for r in range(11):
                z_rh = tuple((x + r) % 11 for x in y_tp)
                for idx in range(11):
                    a, b = z_rh[idx], z_rh[(idx + 1) % 11]
                    if abs(a - b) == 1:
                        md = min(a, b)
                        rem = [z_rh[t] for t in range(11) if t != idx and t != (idx + 1) % 11]
                        res = canon([x if x < md else x - 2 for x in rem])
                        if m + r <= 9:
                            assert res == rot_height(gamma, r)
                        elif m + r >= 11:
                            assert res == rot_height(gamma, r - 2)
                        else:
                            shift = 9 - m - 1 if md == 0 else 9 - m + 1
                            assert md in (0, 9) and res == rot_height(gamma, shift)
verify_lean_transcript(gamma, [
    ('tPlus', 3, 6, False), ('tPlus', 7, 7, False),
    ('cyc', 10), ('xMove', 8, 11), ('cyc', 12), ('tMinus',),
    ('cyc', 1), ('xMove', 3, 6), ('cyc', 2), ('tMinus',),
    ('tMinus',), ('cyc', 2), ('tMinus',), ('cyc', 4), ('tMinus',), ('tMinus',),
], (0,), max_bound=13)
print("[OK] Theorem 1.1: gamma has |S0|=18, |T+(S0)|=2916, |S1_tilde|=3168, 0 X-moves, T- -> S0 (exact shift formula checked on 1980 cases), and 10-move transcript -> e_M(gamma)=4.")

# ---------- 3. Theorem 1.2: Linear family L_N, displaced grid & Gauss code, L_7, L_9, alpha_{2k}, determinants & Jones ----------
def linear_word(N):
    return tuple((2 * j) % N for j in range(N))

for N in range(5, 33, 2):
    L = linear_word(N)
    assert rot_height(L) == L, f"R failed on L_{N}"
    assert sym_word(L) == L, f"S failed on L_{N}"
    assert is_M_rigid(L), f"M-rigidity failed on L_{N}"
print("[OK] Doubling and related words: L_N has dihedral orbit size 1 and is M-rigid for all odd N in 5..31.")

# Final projection of the displaced-return diagram with the z-connectors suppressed.
def segs_intersect_2d(p1, p2, q1, q2):
    (x1, y1), (x2, y2) = p1, p2
    (u1, v1), (u2, v2) = q1, q2
    h1 = (y1 == y2)
    h2 = (v1 == v2)
    if h1 == h2:
        if h1 and y1 == v1 and max(min(x1, x2), min(u1, u2)) < min(max(x1, x2), max(u1, u2)):
            return ('OVERLAP', (0, 0))
        if (not h1) and x1 == u1 and max(min(y1, y2), min(v1, v2)) < min(max(y1, y2), max(v1, v2)):
            return ('OVERLAP', (0, 0))
        return None
    if h1 and not h2 and min(x1, x2) < u1 < max(x1, x2) and min(v1, v2) < y1 < max(v1, v2):
        return ('CROSS', (u1, y1))
    if not h1 and h2 and min(u1, u2) < x1 < max(u1, u2) and min(y1, y2) < v1 < max(y1, y2):
        return ('CROSS', (x1, v1))
    return None

for N in range(5, 70, 2):
    n = (N - 1) // 2
    c = [(j * (n + 1)) % N for j in range(N)]
    y = [(2 * j) % N for j in range(N)]
    for m in range(n + 1):
        assert c[2 * m] == m
    for m in range(n):
        assert c[2 * m + 1] == m + n + 1
    assert len(set(c)) == N and c[0] == 0 < c[n]
    if N % 4 == 1:
        assert c[n] < c[2 * n]
    else:
        assert c[2 * n] < c[n]
    z1, z2 = (3, 2) if N % 4 == 1 else (2, 3)
    eps = 0.25
    segs = []
    for j in range(n):
        segs.append(((c[j], y[j]), (c[j], y[j + 1]), 1, f"V_{j}"))
        if j < n - 1:
            segs.append(((c[j], y[j + 1]), (c[j + 1], y[j + 1]), 0, f"H_{j+1}"))
    top_start = c[n - 1]
    if N % 4 == 3:
        segs.append(((top_start, N - 1), (c[n], N - 1), 0, f"H_{n}"))
        top_start = c[n]
    segs.append(((top_start, N - 1), (N + 1, N - 1), z1, "D1_top"))
    segs.append(((N + 1, N - 1), (N + 1, 1 - eps), z1, "D1_vert"))
    segs.append(((N + 1, 1 - eps), (c[n], 1 - eps), z1, "D1_bot"))
    segs.append(((c[n], 1 - eps), (c[n], 1), z1, "D1_join"))
    for j in range(n, 2 * n):
        segs.append(((c[j], y[j + 1]), (c[j + 1], y[j + 1]), 0, f"H_{j+1}"))
        if j + 1 < 2 * n:
            segs.append(((c[j + 1], y[j + 1]), (c[j + 1], y[j + 2]), 1, f"V_{j+1}"))
    segs.append(((c[2 * n], N - 2), (c[2 * n], N - 2 + eps), z2, "D2_join"))
    segs.append(((c[2 * n], N - 2 + eps), (N + 2, N - 2 + eps), z2, "D2_top"))
    segs.append(((N + 2, N - 2 + eps), (N + 2, 0), z2, "D2_vert"))
    segs.append(((N + 2, 0), (0, 0), 0, "D2_bot_and_H0"))
    for idx in range(len(segs)):
        assert segs[idx][1] == segs[(idx + 1) % len(segs)][0]
    events = []
    num_x = 0
    for a in range(len(segs)):
        for b in range(a + 1, len(segs)):
            p1, p2, za, _ = segs[a]
            q1, q2, zb, _ = segs[b]
            res = segs_intersect_2d(p1, p2, q1, q2)
            if res is None:
                continue
            kind, pt = res
            assert kind == 'CROSS' and za != zb
            over_idx, under_idx = (a, b) if za > zb else (b, a)
            ov = (segs[over_idx][1][0] - segs[over_idx][0][0], segs[over_idx][1][1] - segs[over_idx][0][1])
            uv = (segs[under_idx][1][0] - segs[under_idx][0][0], segs[under_idx][1][1] - segs[under_idx][0][1])
            sgn = 1 if (ov[0] * uv[1] - ov[1] * uv[0]) > 0 else -1
            do = abs(pt[0] - segs[over_idx][0][0]) + abs(pt[1] - segs[over_idx][0][1])
            du = abs(pt[0] - segs[under_idx][0][0]) + abs(pt[1] - segs[under_idx][0][1])
            events.append((over_idx, do, num_x, +1, sgn))
            events.append((under_idx, du, num_x, -1, sgn))
            num_x += 1
    events.sort(key=lambda e: (e[0], e[1]))
    k = (N - 1) // 4 if N % 4 == 1 else (N - 3) // 4
    exp_sgn = +1 if N % 4 == 1 else -1
    assert num_x == 2 * k + 1 and all(e[4] == exp_sgn for e in events)
    relabel = {}
    gauss = []
    roles = {}
    for _, _, xid, ou, sgn in events:
        if xid not in relabel:
            relabel[xid] = len(relabel)
        lab = relabel[xid]
        gauss.append((lab, ou))
        roles.setdefault(lab, []).append(ou)
    assert len(relabel) == num_x
    assert all(len(v) == 2 and sorted(v) == [-1, 1] for v in roles.values())
    assert [x[0] for x in gauss[:num_x]] == list(range(num_x))
    assert [x[0] for x in gauss[num_x:]] == list(range(num_x))
    assert all(gauss[i][1] == -gauss[(i + 1) % (2 * num_x)][1] for i in range(2 * num_x))
print("[OK] Doubling and related words: Displaced-return projection (odd N=5..69): column order, closure, crossing heights, and signed Gauss code.")

# Pure-M0 4-move peeling on L_{4k+3} (k=1..15), including k=1 (trefoil_L7_reduces)
for k_peel in range(1, 16):
    N_peel = 4 * k_peel + 3
    peel_target = (0,) + tuple(range(3, 4 * k_peel, 2)) + (1,) + tuple(range(4, 4 * k_peel + 1, 2)) + (2,)
    verify_lean_transcript(linear_word(N_peel), [
        ('tPlus', 2 * k_peel + 2, 0, True), ('cyc', 2 * k_peel + 3),
        ('xMove', 1, 4 * k_peel + 3), ('cyc', 4 * k_peel + 2), ('tMinus',),
        ('cyc', 2 * k_peel + 1), ('tMinus',), ('cyc', 2 * k_peel + 1),
    ], peel_target, max_bound=N_peel + 2)

# Lean transcripts for L_11 -> 7 and L_15 -> 9
verify_lean_transcript(linear_word(11), [
    ('tPlus', 0, 0, True), ('rot',), ('xMove', 0, 3), ('cyc', 2), ('tMinus',), ('cyc', 4), ('tMinus',),
    ('tPlus', 0, 4, True), ('xMove', 3, 6), ('cyc', 2), ('tMinus',), ('cyc', 4), ('tMinus',), ('rot',), ('cyc', 3),
], (0, 3, 1, 5, 2, 6, 4), max_bound=13)
verify_lean_transcript(linear_word(15), [
    ('tPlus', 0, 0, True), ('rot',), ('xMove', 0, 3), ('cyc', 2), ('tMinus',), ('cyc', 6), ('tMinus',),
    ('tPlus', 0, 4, True), ('xMove', 3, 6), ('cyc', 2), ('tMinus',), ('cyc', 6), ('tMinus',),
    ('tPlus', 0, 0, True), ('rot',), ('cyc', 3), ('xMove', 0, 10), ('cyc', 12), ('tMinus',), ('cyc', 3), ('tMinus',), ('cyc', 5),
], (0, 4, 8, 6, 1, 5, 3, 7, 2), max_bound=17)

# Mod-4 1-step super-rigidity dichotomy check (k=1..6)
assert is_M_rigid((0,)) and not has_T_minus_mod((0,))
for k_sr in range(1, 7):
    tp_4k1 = T_plus_all_raw(linear_word(4 * k_sr + 1))
    assert all(len(X_moves_single_fast(u)) == 0 for u in tp_4k1)
    tp_4k3 = T_plus_all_raw(linear_word(4 * k_sr + 3))
    assert any(len(X_moves_single_fast(u)) > 0 for u in tp_4k3)
print("[OK] Doubling and related words: Mod-4 super-rigidity dichotomy (k=1..6), L_{4k+3} peeling (k=1..15), and bounded paths to lengths 5, 7, 9 at N=7, 11, 15.")

# L_9 -> (0,2,5,1,4,6,3) and L_13 -> (0,2,7,3,5,1,6,8,4) matching Lean L9_reduces & L13_reduces
verify_lean_transcript(linear_word(9), [
    ('tPlus', 0, 2, True), ('tPlus', 8, 1, False), ('cyc', 9), ('xMove', 0, 3),
    ('cyc', 7), ('xMove', 4, 11), ('cyc', 2), ('tMinus',), ('cyc', 4),
    ('tMinus',), ('tMinus',), ('cyc', 4),
], (0, 2, 5, 1, 4, 6, 3), max_bound=13)
verify_lean_transcript(linear_word(13), [
    ('tPlus', 0, 2, True), ('tPlus', 9, 3, True), ('cyc', 3), ('xMove', 4, 15), ('cyc', 4), ('tMinus',), ('cyc', 6), ('tMinus',),
    ('tPlus', 1, 4, False), ('cyc', 2), ('xMove', 3, 6), ('cyc', 3), ('xMove', 6, 13), ('cyc', 2), ('tMinus',), ('cyc', 4), ('tMinus',),
    ('tPlus', 9, 2, False), ('cyc', 9), ('xMove', 0, 3), ('cyc', 10), ('xMove', 0, 10), ('cyc', 12), ('tMinus',),
    ('tPlus', 1, 2, False), ('cyc', 12), ('xMove', 1, 11), ('cyc', 8), ('tMinus',), ('rot',), ('cyc', 3), ('tMinus',),
], (0, 2, 7, 3, 5, 1, 6, 8, 4), max_bound=17)

def bfs_bounded_M(start, max_petals):
    if len(start) > max_petals:
        return set()
    seen = {canon(start)}
    queue = deque([canon(start)])
    while queue:
        w = queue.popleft()
        for q in dihedral_orbit(w):
            if q not in seen:
                seen.add(q)
                queue.append(q)
        for nxt in T_minus_all_raw(w) | X_moves_single_fast(w):
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
        if len(w) + 2 <= max_petals:
            for nxt in T_plus_all_raw(w):
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
    return seen

l9_reach_11 = bfs_bounded_M(linear_word(9), 11)
assert len(l9_reach_11) == 177 and min(len(w) for w in l9_reach_11) == 9
print("[OK] Doubling and related words: L_9 11-petal BFS (177 canonical states, min length 9) and bounded paths to lengths 7, 9 at N=9, 13.")

# alpha_{2k} -> L_{4k-7} (k=3..12) and alpha_4 -> (0)
def alpha_even(k):
    n = 2 * k
    return tuple(range(0, 2 * n - 3, 2)) + (1, 2 * n - 3, 2 * n - 1) + tuple(range(3, 2 * n - 4, 2)) + (2 * n, 2 * n - 2)

verify_lean_transcript(alpha_even(2), [
    ('tPlus', 7, 5, False), ('cyc', 10), ('xMove', 6, 9), ('cyc', 10), ('tMinus',),
    ('cyc', 5), ('xMove', 0, 6), ('cyc', 2), ('tMinus',), ('tMinus',), ('cyc', 2),
    ('tMinus',), ('cyc', 2), ('tMinus',),
], (0,), max_bound=11)

for k in range(3, 13):
    ak = alpha_even(k)
    N = 4 * k + 1
    assert is_M_rigid(ak), f"alpha_{2*k} not M-rigid"
    diffs = {(ak[(i + 1) % N] - ak[i]) % N for i in range(N)}
    assert diffs == {2, 3, 5, 6, 4 * k - 4, 4 * k - 1}
    cands = []
    for i in range(N):
        a, b = ak[i], ak[(i + 1) % N]
        for j in range(i + 2, N):
            if i == 0 and j == N - 1:
                continue
            c1, d1 = ak[j], ak[(j + 1) % N]
            if {c1, d1} in ({(a + 1) % N, (b - 1) % N}, {(a - 1) % N, (b + 1) % N}):
                cands.append((i, (a, b), j, (c1, d1)))
    assert cands == [(2 * k - 1, (1, 4 * k - 3), 4 * k, (4 * k - 2, 0))]
    ops = [
        ('tPlus', 4 * k - 1, 4 * k - 3, False), ('cyc', 4 * k + 2),
        ('xMove', 4 * k - 2, 4 * k + 1), ('cyc', 4 * k + 2), ('tMinus',),
        ('cyc', 2 * k + 1), ('xMove', 0, 4 * k - 2), ('cyc', 2 * k - 2),
        ('tMinus',), ('tMinus',), ('cyc', 2 * k - 2), ('tMinus',),
        ('cyc', 4 * k - 6), ('tMinus',), ('cyc', 2 * k - 4),
    ]
    verify_lean_transcript(ak, ops, linear_word(4 * k - 7), max_bound=N + 2)
print("[OK] Doubling and related words: alpha_{2k} (k=2..12) M-rigidity structure and 8-move reduction to L_{4k-7} (and alpha_4 -> (0)) verified.")

# Determinants & Jones polynomials of L_N and minimal 5-petal exhaustion
def det_mat(M):
    n = len(M)
    A = [[fractions.Fraction(x) for x in row] for row in M]
    d = fractions.Fraction(1)
    for i in range(n):
        piv = i
        while piv < n and A[piv][i] == 0:
            piv += 1
        if piv == n:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            d = -d
        d *= A[i][i]
        for j in range(i + 1, n):
            f = A[j][i] / A[i][i]
            for k in range(i, n):
                A[j][k] -= f * A[i][k]
    return int(abs(d))

def knot_det_from_petal(p):
    N = len(p)
    n = (N - 1) // 2
    verts = {}
    for j in range(N):
        c = (j * (n + 1)) % N
        verts[c] = (p[j], p[(j + 1) % N], j)
    arc_id = [0] * N
    cur_arc = 0
    cross_list = []
    for j in range(N):
        arc_id[j] = cur_arc
        c1 = (j * (n + 1)) % N
        c2 = ((j + 1) * (n + 1)) % N
        r = p[(j + 1) % N]
        step = 1 if c2 > c1 else -1
        for c in range(c1 + step, c2, step):
            y1, y2, over_j = verts[c]
            if min(y1, y2) < r < max(y1, y2):
                cross_list.append((cur_arc, cur_arc + 1, over_j))
                cur_arc += 1
    num_arcs = cur_arc
    if num_arcs <= 1:
        return 1
    mat = [[0] * num_arcs for _ in range(num_arcs)]
    for idx, (a_in, a_out, over_j) in enumerate(cross_list):
        a_out_mod = a_out % num_arcs
        a_over = arc_id[over_j] % num_arcs
        mat[idx][a_in] += 1
        mat[idx][a_out_mod] += 1
        mat[idx][a_over] -= 2
    minor = [row[:-1] for row in mat[:-1]]
    return det_mat(minor)

def jones_from_petal(p):
    N = len(p)
    n = (N - 1) // 2
    c = [(j * (n + 1)) % N for j in range(N)]
    crossings = []
    for j in range(N):
        c1, c2 = c[j], c[(j + 1) % N]
        r = p[(j + 1) % N]
        dx = 1 if c2 > c1 else -1
        for col in range(min(c1, c2) + 1, max(c1, c2)):
            m = c.index(col)
            y1, y2 = p[m], p[(m + 1) % N]
            if min(y1, y2) < r < max(y1, y2):
                dy = 1 if y2 > y1 else -1
                crossings.append((col, r, m, (j + 1) % N, -dy * dx))
    if not crossings:
        return {0: 1}
    events = []
    for xid, (col, r, m, h, sgn) in enumerate(crossings):
        events.append((2 * m, abs(r - p[m]), xid, 'over'))
        j = (h - 1) % N
        events.append((2 * j + 1, abs(col - c[j]), xid, 'under'))
    events.sort()
    M = len(crossings)
    over_in, over_out, under_in, under_out = {}, {}, {}, {}
    for e_idx, (_, _, xid, role) in enumerate(events):
        ein, eout = e_idx, (e_idx + 1) % (2 * M)
        if role == 'over':
            over_in[xid], over_out[xid] = ein, eout
        else:
            under_in[xid], under_out[xid] = ein, eout
    writhe = sum(x[4] for x in crossings)
    a_pairs, b_pairs = [], []
    for xid, (_, _, _, _, sgn) in enumerate(crossings):
        oi, oo, ui, uo = over_in[xid], over_out[xid], under_in[xid], under_out[xid]
        if sgn == 1:
            a_pairs.append(((oo, ui), (uo, oi)))
            b_pairs.append(((oo, uo), (oi, ui)))
        else:
            a_pairs.append(((oo, uo), (ui, oi)))
            b_pairs.append(((oo, ui), (oi, uo)))
    poly = {}
    for mask in range(1 << M):
        adj = [[] for _ in range(2 * M)]
        a_exp = 0
        for xid in range(M):
            pair_set = b_pairs[xid] if ((mask >> xid) & 1) else a_pairs[xid]
            a_exp += -1 if ((mask >> xid) & 1) else 1
            for u, v in pair_set:
                adj[u].append(v)
                adj[v].append(u)
        vis = [False] * (2 * M)
        loops = 0
        for v in range(2 * M):
            if not vis[v]:
                loops += 1
                st = [v]
                vis[v] = True
                while st:
                    cur = st.pop()
                    for nxt in adj[cur]:
                        if not vis[nxt]:
                            vis[nxt] = True
                            st.append(nxt)
        k_lp = loops - 1
        sgn_k = -1 if (k_lp % 2 == 1) else 1
        for j in range(k_lp + 1):
            e = a_exp + 2 * k_lp - 4 * j
            poly[e] = poly.get(e, 0) + sgn_k * math.comb(k_lp, j)
    norm_sign = -1 if (abs(writhe) % 2 == 1) else 1
    jones_t = {}
    for e, coeff in poly.items():
        if coeff:
            t_exp, remainder = divmod(3 * writhe - e, 4)
            assert remainder == 0, "The Jones exponents of a knot must be integral."
            jones_t[t_exp] = jones_t.get(t_exp, 0) + norm_sign * coeff
    return {k: v for k, v in sorted(jones_t.items()) if v}

for k in range(1, 7):
    d1 = knot_det_from_petal(linear_word(4 * k + 1))
    d2 = knot_det_from_petal(linear_word(4 * k + 3))
    assert d1 == 2 * k + 1 and d2 == 2 * k + 1
five_dets = {knot_det_from_petal((0,) + perm) for perm in itertools.permutations(range(1, 5))}
assert five_dets == {1, 3}
assert knot_det_from_petal((0, 2, 5, 1, 4, 6, 3)) == 5
assert knot_det_from_petal((0, 3, 1, 5, 2, 6, 4)) == 5
assert knot_det_from_petal((0, 4, 8, 6, 1, 5, 3, 7, 2)) == 7
assert knot_det_from_petal((0, 2, 7, 3, 5, 1, 6, 8, 4)) == 7
assert jones_from_petal(linear_word(5)) == {1: 1, 3: 1, 4: -1}
assert jones_from_petal(linear_word(7)) == {-4: -1, -3: 1, -1: 1} == jones_from_petal((0, 3, 1, 4, 2))
assert jones_from_petal(linear_word(9)) == {2: 1, 4: 1, 5: -1, 6: 1, 7: -1} == jones_from_petal((0, 2, 5, 1, 4, 6, 3))
print("[OK] Fox-coloring determinants (det(L_{4k+1})=det(L_{4k+3})=2k+1, 5-petal dets={1,3} vs det(L_9)=5) & Jones polynomials verified.")

# ---------- 4. Theorem 1.3: Explicit closed-form Omega_N for N = 9..61 ----------
def explicit_omega(N):
    if N == 9:
        return (0, 2, 5, 3, 8, 1, 7, 4, 6)
    if N == 11:
        return (0, 9, 1, 7, 4, 6, 10, 2, 5, 3, 8)
    if N == 15:
        return (0, 13, 11, 1, 7, 4, 6, 14, 2, 5, 3, 8, 10, 12, 9)
    if N % 4 == 1:
        k = (N - 1) // 4
        b1 = []
        lo, hi = 11, 4 * k - 1
        while lo < hi:
            b1.extend([lo, hi])
            lo += 2
            hi -= 2
        b1.append(lo)
        b2 = [v for i in range(k - 3) for v in (4 * k - 2 * i, 10 + 2 * i)] + [2 * k + 4]
        return (0,) + tuple(b1) + (1, 7, 4, 6) + tuple(b2) + (2, 5, 3, 8, 2 * k + 6, 9)
    else:
        k = (N + 1) // 4
        b1 = [v for i in range(k - 3) for v in (2 * k + 4 - 2 * i, 2 * k + 6 + 2 * i)] + [10]
        b2 = [2 * k + 3] + [v for i in range(k - 4) for v in (2 * k + 1 - 2 * i, 2 * k + 7 + 2 * i)] + [9]
        return (0,) + tuple(b1) + (1, 7, 4, 6, 2 * k + 5, 2, 5, 3, 8) + tuple(b2)

verify_lean_transcript(explicit_omega(9), [
    ('tPlus', 2, 6, False), ('cyc', 2), ('xMove', 4, 7), ('cyc', 2), ('tMinus',),
    ('cyc', 4), ('xMove', 3, 6), ('cyc', 2), ('tMinus',), ('tMinus',), ('cyc', 2), ('tMinus',), ('tMinus',),
], (0,), max_bound=11, expected_insertions=1)
verify_lean_transcript(explicit_omega(11), [
    ('tPlus', 8, 6, False), ('cyc', 8), ('xMove', 4, 7), ('cyc', 2), ('tMinus',),
    ('cyc', 6), ('xMove', 3, 6), ('cyc', 2), ('tMinus',), ('tMinus',), ('cyc', 4),
    ('tMinus',), ('cyc', 3), ('tMinus',), ('cyc', 1), ('tMinus',),
], (0,), max_bound=13, expected_insertions=1)
verify_lean_transcript(explicit_omega(13), [
    ('tPlus', 8, 6, False), ('cyc', 8), ('xMove', 4, 7), ('cyc', 2), ('tMinus',),
    ('cyc', 8), ('xMove', 3, 6), ('cyc', 2), ('tMinus',), ('tMinus',), ('cyc', 6),
    ('tMinus',), ('cyc', 5), ('tMinus',), ('cyc', 2), ('tMinus',), ('tMinus',),
], (0,), max_bound=15, expected_insertions=1)
verify_lean_transcript(explicit_omega(15), [
    ('tPlus', 9, 6, False), ('cyc', 9), ('xMove', 4, 7), ('cyc', 2), ('tMinus',),
    ('cyc', 10), ('xMove', 3, 6), ('cyc', 2), ('tMinus',), ('tMinus',), ('cyc', 8),
    ('tMinus',), ('cyc', 7), ('tMinus',), ('cyc', 3), ('tMinus',), ('cyc', 4),
    ('tMinus',), ('tMinus',),
], (0,), max_bound=17, expected_insertions=1)

# Adams et al. (2015) 11-petal unknot [0,8,2,4,6,9,1,3,7,10,5]
adams11 = (0, 8, 2, 4, 6, 9, 1, 3, 7, 10, 5)
assert is_M_rigid(adams11)
assert canon(adams11) not in dihedral_orbit(explicit_omega(11))
assert canon(tuple(reversed(adams11))) not in dihedral_orbit(explicit_omega(11))
verify_lean_transcript(adams11, [
    ('tPlus', 5, 0, True), ('cyc', 1), ('xMove', 1, 7), ('cyc', 2), ('tMinus',),
    ('tPlus', 6, 1, True), ('cyc', 11), ('xMove', 2, 8), ('cyc', 6), ('tMinus',),
    ('cyc', 4), ('xMove', 0, 3), ('cyc', 6), ('tMinus',), ('cyc', 5), ('tMinus',),
    ('cyc', 4), ('tMinus',), ('tMinus',), ('tMinus',),
], (0,), max_bound=13)

def check_omega_edges(word):
    """Compare the complete finite edge census with the height matches in the article and check their forced pairs."""
    N = len(word)
    edges = list(zip(word, word[1:] + word[:1]))
    actual = set()
    for i, (a, b) in enumerate(edges):
        shifted = ({(a + 1) % N, (b - 1) % N}, {(a - 1) % N, (b + 1) % N})
        for j in range(i + 2, N):
            if i == 0 and j == N - 1:
                continue
            if set(edges[j]) in shifted:
                actual.add((i, j))

    if N == 9:
        classified = {(0, 3): (5, 2, 8, (4, 0)), (3, 6): (8, 3, 7, (4, 0))}
    elif N == 11:
        classified = {(2, 10): (6, 0, 7, (6, 2)), (3, 9): (5, 3, 7, (4, 0))}
    elif N == 15:
        classified = {(4, 10): (6, 3, 7, (4, 0))}
    elif N % 4 == 1:
        k = (N - 1) // 4
        classified = {
            (2*k - 3, 4*k - 3): (2*k - 1, 3, 7, (2*k - 2, 0)),
            (2*k - 5, 4*k - 6): (4*k - 2, 1, 2*k + 4, (2*k, 2)),
        }
        if k >= 4:
            classified[2*k, 4*k] = (4*k - 6, 9, 4*k, (2*k - 2, 2*k - 8))
        for i in range(k - 3):
            classified[2*i + 1, 2*k + 2*i] = (
                4*k - 6, 10 + 2*i, 4*k - 1 - 2*i, (2*k, 2*(k - 4 - i)))
        for i in range(k - 4):
            classified[2*i + 1, 2*k + 2*i + 2] = (
                4*k - 6, 11 + 2*i, 4*k - 2 - 2*i, (2*k - 2, 2*(k - 5 - i)))
    else:
        k = (N + 1) // 4
        classified = {(2*k - 3, 2*k + 3): (2*k - 1, 3, 7, (4, 0))}
        for i in range(k - 3):
            classified[2*i + 2, 2*k + 6 + 2*i] = (
                2*k, 2*k + 1 - 2*i, 2*k + 6 + 2*i, (2*k + 2, 2*k - 4 - 2*i))
        for i in range(1, k - 3):
            classified[2*i + 2, 2*k + 4 + 2*i] = (
                2*k, 2*k + 2 - 2*i, 2*k + 5 + 2*i, (2*k, 2*k - 4 - 2*i))

    assert actual == classified.keys(), (N, actual ^ classified.keys())
    for (i, j), (t, low, high, expected_arc) in classified.items():
        assert set(edges[i] + edges[j]) == {low, (low + 1) % N, high, (high + 1) % N}
        inner_length = j - i - 2
        start, length = (i + 2, inner_length) if inner_length % 2 == 0 else (j + 2, N - 4 - inner_length)
        offset = (t - start) % N
        assert (length, offset) == expected_arc, (N, i, j)
        assert offset % 2 == 0 and offset + 1 < length, (N, i, j, t)
        first_gap = {x % N for x in range(low + 2, high)}
        second_gap = {x % N for x in range(high + 2, low + N)}
        u, v = edges[t]
        assert (u in first_gap and v in second_gap) or (u in second_gap and v in first_gap), (N, i, j)


def delete_height_pair(word, low):
    """Delete the cyclic edge with the specified consecutive heights."""
    j = word.index(low)
    if word[(j + 1) % len(word)] != low + 1:
        j = (j - 1) % len(word)
        assert word[j] == low + 1
    return canon(verify_lean_transcript(word, [('cyc', j), ('tMinus',)], expected_insertions=0))


omega_extension = (63, 65, 67, 69, 73, 81, 101, 127, 151, 201)
for N in itertools.chain(range(9, 63, 2), omega_extension):
    om = explicit_omega(N)
    assert len(om) == N and sorted(om) == list(range(N)), f"Invalid perm Omega_{N}"
    assert is_M_rigid(om), f"Omega_{N} not M-rigid!"
    check_omega_edges(om)
    if N >= 13 and N != 15:
        # Replay the two exchanges in the unknot reduction using the stated basepoints.
        k_om = (N - 1) // 4 if N % 4 == 1 else (N + 1) // 4
        j2 = om.index(2)
        b1_expected = 4 * k_om - 4 if N % 4 == 1 else 2 * k_om + 2
        b2_expected = 2 * k_om - 1
        assert j2 + 1 == b1_expected
        ops_om = [
            ('tPlus', j2 + 1, 6, False),
            ('cyc', b1_expected),
            ('xMove', 4, 7),
            ('cyc', 2),
            ('tMinus',),
        ]
        w_tmp = canon(verify_lean_transcript(om, ops_om, max_bound=N + 2, expected_insertions=1))
        assert w_tmp[b2_expected] == 5, f"Expected p[b2]=5 at {b2_expected}, got {w_tmp[b2_expected]}"
        cur = canon(verify_lean_transcript(
            w_tmp, [('cyc', b2_expected), ('xMove', 3, 6)], max_bound=N + 2, expected_insertions=0,
        ))
        for low in (4, 2, 1, 1, 0):
            cur = delete_height_pair(cur, low)
        if N > 13:
            while len(cur) > 5:
                cur = delete_height_pair(rot_height(cur), 0)
            expected = (0, 4, 2, 1, 3) if N % 4 == 1 else (0, 3, 1, 2, 4)
            assert cur == expected
            cur = delete_height_pair(cur, 1)
        assert delete_height_pair(cur, 1) == (0,)
print(f"[OK] Omega_N rigidity and prescribed one-insertion reductions to (0): odd N=9..61 and {omega_extension}.")
print(f"[OK] Omega_N exact exchange-edge census and forced pairs: odd N=9..61 and {omega_extension}.")

# ---------- 5. Theorem 5.1: Exact N=7 counts, analytic bounds, and Monte Carlo ----------
cnt_a7 = cnt_ab7 = cnt_m7 = cnt_a7_0 = cnt_ab7_0 = cnt_m7_0 = 0
for perm in itertools.permutations(range(1, 7)):
    p = (0,) + perm
    if not has_T_minus_mod(p):
        cnt_a7 += 1
        if has_X_in_rot_orbit(p):
            cnt_ab7 += 1
        else:
            cnt_m7 += 1
    if all(abs(p[i] - p[(i + 1) % 7]) != 1 for i in range(7)):
        cnt_a7_0 += 1
        if X_moves_single_fast(p):
            cnt_ab7_0 += 1
        else:
            cnt_m7_0 += 1
assert (cnt_a7, cnt_ab7, cnt_m7) == (46, 0, 46)
assert (cnt_a7_0, cnt_ab7_0, cnt_m7_0) == (66, 8, 58)
w_a0 = (0, 6, 2, 4, 1, 5, 3)
assert all(abs(w_a0[i] - w_a0[(i + 1) % 7]) != 1 for i in range(7)) and X_moves_single_fast(w_a0)

for k_om in range(5, 16):
    om_k = explicit_omega(4 * k_om - 1)
    g1 = [abs(om_k[i + 1] - om_k[i]) for i in range(1, 2 * k_om - 5)]
    g2 = [abs(om_k[i + 1] - om_k[i]) for i in range(2 * k_om + 5, 4 * k_om - 2)]
    assert max(g1) == 4 * k_om - 12 and max(g2) == 4 * k_om - 12
for N in range(9, 33, 2):
    M_trunc = 2 * ((N - 2) // 4)
    assert M_trunc % 2 == 0 and M_trunc + 1 <= (N - 1) // 2 < N / 2
    m1 = (N - 5) // 2
    assert sum(math.comb(m1, t) / math.comb(2 * m1, 2 * t) for t in range(1, m1 // 2 + 1)) < 2.0 / (2 * m1 - 1)
    for k in range(1, N // 2 + 1):
        sk = sum((N / c) * math.comb(k - 1, c - 1) * math.comb(N - k - 1, c - 1) * (2**c) * math.factorial(N - k - 1) / math.factorial(N - 1)
                 for c in range(1, k + 1))
        assert abs(sk - (2**k) / math.factorial(k)) <= 2.0 * k * k * (2**k) / (math.factorial(k) * N) + 1e-12
print("[OK] Enumeration and probability bounds: N=7 exact (46/720, 0/720, 66/720, 8/720), a=0 example, Omega_{4k-1} band gaps, Bonferroni M<=N/2, inclusion-exclusion and pairing bounds verified.")

random.seed(20261126)
samples = 50000
print(f"\nPetaluma Monte Carlo (samples={samples}, limit e^-2 = {math.exp(-2):.6f}):")
print("N | P(no T^-_mod) | P(M-rigid) | P(M0-rigid) | P(A_N cap B_N)")
for N in [7, 9, 11, 15, 21, 31, 51, 101]:
    c_no_tm = 0
    c_m_rig = 0
    c_m0_rig = 0
    for _ in range(samples):
        arr = list(range(1, N))
        random.shuffle(arr)
        p = (0,) + tuple(arr)
        if not has_T_minus_mod(p):
            c_no_tm += 1
            if not has_X_in_rot_orbit(p):
                c_m_rig += 1
        if is_M0_rigid(p):
            c_m0_rig += 1
    p_a = c_no_tm / samples
    p_mr = c_m_rig / samples
    p_m0r = c_m0_rig / samples
    p_ab = (c_no_tm - c_m_rig) / samples
    print(f"{N:3d} | {p_a:.5f} | {p_mr:.5f} | {p_m0r:.5f} | {p_ab:.5f}")

print("\nALL CHECKS PASSED")
