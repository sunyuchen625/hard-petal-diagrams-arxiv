#!/usr/bin/env python3
"""Exact reproduction of Remark 6.3 and the certified N=9 figure-eight example.

This script is deliberately independent of the top-level checks and Monte Carlo
in ``verify_all.py``.  It loads only the pure combinatorial functions from that
file by AST extraction, then performs exact small-N enumeration, Jones exclusion,
a winding-matrix Alexander check, and the explicit 13-petal transcript for
``p_{4_1} = (0,4,8,1,5,7,2,6,3)``.

Run from the repository root with:
    python3 -I scripts/verify_small_n.py
"""
from __future__ import annotations

import ast
from collections import Counter, deque
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
import platform
import time

if not __debug__:
    raise SystemExit("Do not run this verifier with python -O; assertions are required.")

HERE = Path(__file__).resolve().parent
VERIFY = HERE / "verify_all.py"
CANDIDATE = (0, 4, 8, 1, 5, 7, 2, 6, 3)
TARGET_41 = (0, 2, 4, 1, 6, 3, 5)
W4 = (0, 5, 3, 1, 4, 6, 2)
EXPECTED_W4_GAUSS = [
    "U1(-1)", "O2(-1)", "U3(+1)", "O4(+1)",
    "U2(-1)", "O1(-1)", "U4(+1)", "O3(+1)",
]

# Exact transcript verified by verify_all.verify_lean_transcript(..., max_bound=13).
PATH_OPS = [
    ("tPlus", 6, 9, False), ("tPlus", 10, 10, False),
    ("cyc", 2), ("xMove", 6, 9), ("cyc", 2), ("tMinus",),
    ("cyc", 7), ("tPlus", 3, 7, True),
    ("cyc", 4), ("xMove", 5, 8), ("cyc", 10), ("tMinus",),
    ("cyc", 9), ("xMove", 1, 4), ("cyc", 8), ("tMinus",),
    ("cyc", 3), ("tMinus",), ("cyc", 6),
    ("rot",), ("rot",), ("rot",), ("cyc", 2),
]


def load_core():
    """Load pure functions without executing verify_all.py's top-level checks."""
    names = {
        "canon", "dihedral_orbit", "has_T_minus_mod", "has_X_in_rot_orbit",
        "T_plus_all_raw", "T_minus_all_raw", "X_moves_single_fast",
        "is_M_rigid", "jones_from_petal", "knot_det_from_petal", "det_mat",
        "verify_lean_transcript",
    }
    tree = ast.parse(VERIFY.read_text(encoding="utf-8"), filename=str(VERIFY))
    body = [
        node for node in tree.body
        if isinstance(node, ast.FunctionDef) and node.name in names
    ]
    ns = {
        "itertools": itertools,
        "math": math,
        "fractions": __import__("fractions"),
    }
    exec(compile(ast.Module(body=body, type_ignores=[]), str(VERIFY), "exec"), ns)
    return ns


C = load_core()
canon = C["canon"]
dihedral_orbit = C["dihedral_orbit"]
T_plus_all_raw = C["T_plus_all_raw"]
T_minus_all_raw = C["T_minus_all_raw"]
X_moves_single_fast = C["X_moves_single_fast"]
is_M_rigid = C["is_M_rigid"]
jones_from_petal = C["jones_from_petal"]
knot_det_from_petal = C["knot_det_from_petal"]


# ---------- Laurent polynomials and the winding-matrix Alexander formula ----------

def clean(poly):
    return {k: v for k, v in poly.items() if v}


def padd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
    return clean(out)


def pneg(a):
    return {k: -v for k, v in a.items()}


def psub(a, b):
    return padd(a, pneg(b))


def pmul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] = out.get(i + j, 0) + x * y
    return clean(out)


def pscale(a, c):
    return clean({k: c * v for k, v in a.items()})


def pdiv_exact(a, b):
    """Exact division in Z[t,t^-1]."""
    a, b = clean(a), clean(b)
    if not b:
        raise ZeroDivisionError
    out = {}
    while a:
        ea, ca = max(a), a[max(a)]
        eb, cb = max(b), b[max(b)]
        if ca % cb:
            raise ValueError(f"non-exact coefficient division {ca}/{cb}")
        exponent, coefficient = ea - eb, ca // cb
        out[exponent] = out.get(exponent, 0) + coefficient
        a = psub(a, {exponent + k: coefficient * v for k, v in b.items()})
    return clean(out)


def pdet_bareiss(matrix):
    n = len(matrix)
    if n == 0:
        return {0: 1}
    a = [[dict(entry) for entry in row] for row in matrix]
    sign, previous = 1, {0: 1}
    for k in range(n - 1):
        pivot_row = next((i for i in range(k, n) if a[i][k]), None)
        if pivot_row is None:
            return {}
        if pivot_row != k:
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = psub(pmul(a[i][j], pivot), pmul(a[i][k], a[k][j]))
                a[i][j] = pdiv_exact(numerator, previous)
            a[i][k] = {}
        previous = pivot
    return pscale(a[n - 1][n - 1], sign)


def winding_matrix(p):
    n = len(p)
    columns = [(j * ((n - 1) // 2 + 1)) % n for j in range(n)]
    verticals = []
    for j in range(n):
        y1, y2 = p[j], p[(j + 1) % n]
        verticals.append((columns[j], y1, y2, 1 if y2 > y1 else -1))
    matrix = []
    for y in range(n):
        row = []
        yy = y + 0.5
        for x in range(n):
            xx = x + 0.5
            winding = sum(
                sign for column, y1, y2, sign in verticals
                if column > xx and min(y1, y2) < yy < max(y1, y2)
            )
            row.append({winding: 1})
        matrix.append(row)
    return matrix


def normalize_alexander(poly):
    poly = clean(poly)
    if not poly:
        return poly
    lead = poly[max(poly)]
    poly = {k: Fraction(v, lead) for k, v in poly.items()}
    denominator = 1
    for value in poly.values():
        denominator = math.lcm(denominator, value.denominator)
    poly = {k: int(value * denominator) for k, value in poly.items()}
    divisor = 0
    for value in poly.values():
        divisor = math.gcd(divisor, abs(value))
    poly = {k: value // divisor for k, value in poly.items()}
    low, high = min(poly), max(poly)
    if (low + high) % 2 == 0:
        shift = (low + high) // 2
        poly = {k - shift: value for k, value in poly.items()}
    if sum(poly.values()) < 0:
        poly = pneg(poly)
    return poly


def alexander_from_petal(p):
    """det(t^w)/(1-t)^(N-1), normalized symmetrically with Delta(1)=1."""
    poly = pdet_bareiss(winding_matrix(p))
    for _ in range(len(p) - 1):
        poly = pdiv_exact(poly, {0: 1, 1: -1})
    return normalize_alexander(poly)


# ---------- Enumeration and invariants ----------

def canonical_words(n):
    for permutation in itertools.permutations(range(1, n)):
        yield (0,) + permutation


def enumerate_rigid(n):
    return [p for p in canonical_words(n) if is_M_rigid(p)]


def jones_key(p):
    return tuple(sorted(jones_from_petal(p).items()))


def poly_text(poly):
    if isinstance(poly, tuple):
        poly = dict(poly)
    if not poly:
        return "1"
    return " + ".join(f"{v}*t^{k}" for k, v in sorted(poly.items()))


def crossing_count(p):
    n = len(p)
    columns = [(j * ((n - 1) // 2 + 1)) % n for j in range(n)]
    total = 0
    for j in range(n):
        c1, c2 = columns[j], columns[(j + 1) % n]
        row = p[(j + 1) % n]
        for column in range(min(c1, c2) + 1, max(c1, c2)):
            m = columns.index(column)
            if min(p[m], p[(m + 1) % n]) < row < max(p[m], p[(m + 1) % n]):
                total += 1
    return total


def grid_gauss_code(p):
    """Return the signed Gauss code in actual traversal order.

    Segments are stored in knot order: V_0,H_1,V_1,H_2,...,V_{N-1},H_N.
    Events are sorted by (segment index, distance along segment), then crossing
    labels are assigned at first encounter.
    """
    n = len(p)
    columns = [(j * ((n - 1) // 2 + 1)) % n for j in range(n)]
    segments = []
    for j in range(n):
        y1, y2 = p[j], p[(j + 1) % n]
        segments.append(((columns[j], y1), (columns[j], y2), 1, f"V{j}"))
        segments.append(((columns[j], y2), (columns[(j + 1) % n], y2), 0, f"H{j+1}"))

    events = []
    crossing_id = 0
    for a in range(len(segments)):
        p1, p2, za, _ = segments[a]
        for b in range(a + 1, len(segments)):
            q1, q2, zb, _ = segments[b]
            if za == zb:
                continue
            point = None
            if p1[0] == p2[0] and q1[1] == q2[1]:
                x, y = p1[0], q1[1]
                if (min(p1[1], p2[1]) < y < max(p1[1], p2[1])
                        and min(q1[0], q2[0]) < x < max(q1[0], q2[0])):
                    point = (x, y)
            elif p1[1] == p2[1] and q1[0] == q2[0]:
                x, y = q1[0], p1[1]
                if (min(q1[1], q2[1]) < y < max(q1[1], q2[1])
                        and min(p1[0], p2[0]) < x < max(p1[0], p2[0])):
                    point = (x, y)
            if point is None:
                continue

            over, under = (a, b) if za > zb else (b, a)
            x, y = point
            over_tangent = (
                segments[over][1][0] - segments[over][0][0],
                segments[over][1][1] - segments[over][0][1],
            )
            under_tangent = (
                segments[under][1][0] - segments[under][0][0],
                segments[under][1][1] - segments[under][0][1],
            )
            determinant = (over_tangent[0] * under_tangent[1]
                           - over_tangent[1] * under_tangent[0])
            sign = 1 if determinant > 0 else -1
            over_distance = (abs(x - segments[over][0][0])
                             + abs(y - segments[over][0][1]))
            under_distance = (abs(x - segments[under][0][0])
                              + abs(y - segments[under][0][1]))
            events.append((over, over_distance, crossing_id, "O", sign))
            events.append((under, under_distance, crossing_id, "U", sign))
            crossing_id += 1

    events.sort(key=lambda event: (event[0], event[1]))
    labels = {}
    roles = {}
    signs = {}
    code = []
    for _, _, crossing, role, sign in events:
        if crossing not in labels:
            labels[crossing] = len(labels) + 1
        label = labels[crossing]
        roles.setdefault(label, []).append(role)
        signs[label] = sign
        code.append(f"{role}{label}({sign:+d})")

    assert len(labels) == crossing_id
    assert all(len(value) == 2 and sorted(value) == ["O", "U"]
               for value in roles.values())
    return code, crossing_id, sum(signs.values())


def orbit_representatives(words):
    word_set = set(words)
    seen = set()
    representatives = []
    for word in words:
        if word in seen:
            continue
        orbit = dihedral_orbit(word)
        assert orbit.issubset(word_set)
        seen |= orbit
        representatives.append((min(orbit), orbit))
    assert seen == word_set
    return representatives


# ---------- Bounded reachability ----------

def bfs_bounded(start, max_petals):
    start = canon(start)
    parent = {start: None}
    queue = deque([start])
    while queue:
        word = queue.popleft()
        successors = (dihedral_orbit(word) | X_moves_single_fast(word)
                      | T_minus_all_raw(word))
        if len(word) + 2 <= max_petals:
            successors |= T_plus_all_raw(word)
        for nxt in successors:
            if nxt not in parent:
                parent[nxt] = word
                queue.append(nxt)
    return parent


def bfs_to_target(start, target, max_petals=13):
    start = canon(start)
    target_orbit = dihedral_orbit(target)
    started = time.perf_counter()
    if start in target_orbit:
        return {
            "found": True,
            "path": [start],
            "states": 1,
            "seconds": time.perf_counter() - started,
        }
    parent = {start: None}
    queue = deque([start])
    while queue:
        word = queue.popleft()
        groups = [
            dihedral_orbit(word) | X_moves_single_fast(word) | T_minus_all_raw(word),
        ]
        if len(word) + 2 <= max_petals:
            groups.append(T_plus_all_raw(word))
        for successors in groups:
            for nxt in successors:
                if nxt in parent:
                    continue
                parent[nxt] = word
                if nxt in target_orbit:
                    path = []
                    node = nxt
                    while node is not None:
                        path.append(node)
                        node = parent[node]
                    return {
                        "found": True,
                        "path": path[::-1],
                        "states": len(parent),
                        "seconds": time.perf_counter() - started,
                    }
                queue.append(nxt)
    return {
        "found": False,
        "states": len(parent),
        "seconds": time.perf_counter() - started,
    }


# ---------- Main ----------

def main():
    started = time.perf_counter()

    words_by_n = {}
    jones_by_n = {}
    jones_le_7 = {((0, 1),)}
    for n in (1, 3, 5, 7):
        words = list(canonical_words(n))
        keys = {jones_key(p) for p in words}
        words_by_n[n] = len(words)
        jones_by_n[n] = keys
        jones_le_7 |= keys
    assert len(jones_le_7) == 10
    jones_le_3 = jones_by_n[1] | jones_by_n[3]
    jones_le_5 = jones_le_3 | jones_by_n[5]
    assert len(jones_le_5) == 3

    rigid = {n: enumerate_rigid(n) for n in (5, 7, 9)}
    assert [len(rigid[n]) for n in (5, 7, 9)] == [2, 46, 2530]

    count5 = Counter(jones_key(p) for p in rigid[5])
    minimal5 = sum(value for key, value in count5.items() if key not in jones_le_3)
    assert minimal5 == len(rigid[5]) == 2
    count7 = Counter(jones_key(p) for p in rigid[7])
    minimal7 = {key: value for key, value in count7.items() if key not in jones_le_5}
    assert sum(minimal7.values()) == 44 and sum(count7.values()) == 46

    representatives9 = orbit_representatives(rigid[9])
    assert len(representatives9) == 186
    inside9 = Counter()
    outside9 = 0
    figure8_orbits = []
    figure8_jones = ((-2, 1), (-1, -1), (0, 1), (1, -1), (2, 1))
    for _, orbit in representatives9:
        representative = min(orbit, key=crossing_count)
        key = jones_key(representative)
        if key in jones_le_7:
            inside9[key] += len(orbit)
        else:
            outside9 += len(orbit)
        if key == figure8_jones:
            figure8_orbits.append((representative, len(orbit)))
    assert outside9 == 2060 and sum(inside9.values()) == 470
    assert len(figure8_orbits) == 2 and all(size == 9 for _, size in figure8_orbits)

    alexander_checks = 0
    for n in (5, 7):
        for p in canonical_words(n):
            alexander = alexander_from_petal(p)
            determinant = abs(sum(value * ((-1) ** exponent)
                                  for exponent, value in alexander.items()))
            assert determinant == knot_det_from_petal(p)
            alexander_checks += 1

    # Candidate lower bound and exact transcript.
    orbit = dihedral_orbit(CANDIDATE)
    insertion_layer = set().union(*(T_plus_all_raw(word) for word in orbit))
    insertion_with_x = sum(bool(X_moves_single_fast(word)) for word in insertion_layer)
    insertion_bad_tminus = sum(
        not T_minus_all_raw(word).issubset(orbit) for word in insertion_layer
    )
    assert is_M_rigid(CANDIDATE) and len(orbit) == 9
    assert canon(tuple(8 - x for x in CANDIDATE)) not in orbit
    assert jones_key(CANDIDATE) == figure8_jones
    assert len(insertion_layer) == 1458
    assert insertion_with_x == 0 and insertion_bad_tminus == 0

    reachable_11 = bfs_bounded(CANDIDATE, 11)
    assert len(reachable_11) == 1593
    assert not any(len(word) == 7 for word in reachable_11)

    # Topological certificate for the target: a reduced alternating four-crossing
    # diagram with the standard figure-eight Gauss code and writhe zero.
    w4_code, w4_crossings, w4_writhe = grid_gauss_code(W4)
    assert w4_crossings == 4 and w4_writhe == 0
    assert w4_code == EXPECTED_W4_GAUSS
    assert all(w4_code[i][0] != w4_code[(i + 1) % len(w4_code)][0]
               for i in range(len(w4_code)))
    chords = [
        [i for i, token in enumerate(w4_code) if token[1] == str(label)]
        for label in range(1, 5)
    ]
    for a, b in chords:
        assert any((a < c < b) != (a < d < b) for c, d in chords)
    assert TARGET_41 in dihedral_orbit(canon(tuple(6 - x for x in W4)))
    C["verify_lean_transcript"](CANDIDATE, PATH_OPS, TARGET_41, max_bound=13)
    search13 = bfs_to_target(CANDIDATE, TARGET_41, 13)
    assert search13["found"] and max(map(len, search13["path"])) == 13
    assert bfs_to_target((0,), (0,), max_petals=1)["path"] == [(0,)]
    C["verify_lean_transcript"]((0, 1, 2), [("sym",)], (0, 1, 2))
    try:
        C["verify_lean_transcript"]((0, 1, 2), [("tMinus",)], (0,), max_bound=1)
    except AssertionError:
        pass
    else:
        raise AssertionError("initial bound violation was not rejected")

    summary = {
        "canonical_words": {str(n): words_by_n[n] for n in (5, 7)},
        "canonical_words_9": 40320,
        "rigid_counts": {str(n): len(rigid[n]) for n in (5, 7, 9)},
        "rigid9_dihedral_orbits": len(representatives9),
        "jones_set_sizes": {"le5": len(jones_le_5), "le7": len(jones_le_7)},
        "minimal_by_jones_exclusion": {"5": minimal5, "7": sum(minimal7.values()), "9_at_least": outside9},
        "rigid7_minimal_jones_multiplicities": {
            poly_text(key): count for key, count in sorted(minimal7.items())
        },
        "rigid9_matching_le7": sum(inside9.values()),
        "rigid9_jones_multiplicities_matching_le7": {
            poly_text(key): count for key, count in sorted(inside9.items())
        },
        "alexander_determinant_cross_checks": alexander_checks,
        "candidate": {
            "word": CANDIDATE,
            "M_rigid": True,
            "dihedral_orbit_size": len(orbit),
            "Tplus_orbit_size": len(insertion_layer),
            "Tplus_states_with_X": insertion_with_x,
            "BFS_le11_states": len(reachable_11),
            "path_max_petals": max(map(len, search13["path"])),
            "path_states_when_found": search13["states"],
            "target_Gauss_code": w4_code,
            "target_writhe": w4_writhe,
            "excess_M": 4,
        },
        "seconds": time.perf_counter() - started,
        "python": platform.python_version(),
        "platform": platform.platform(),
    }
    print(json.dumps(summary, indent=2))
    print("ALL SMALL-N CHECKS PASSED")


if __name__ == "__main__":
    main()
