#!/usr/bin/env python3
"""Enumerate rigid words at small sizes and check the figure-eight reduction."""
from __future__ import annotations

import ast
from collections import Counter, deque
import itertools
import json
import math
from pathlib import Path
import platform
import time

if not __debug__:
    raise SystemExit("Do not run this verifier with python -O; assertions are required.")

HERE = Path(__file__).resolve().parent
VERIFY = HERE / "verify_all.py"
CANDIDATE = (0, 4, 8, 1, 5, 7, 2, 6, 3)
TARGET_41 = (0, 2, 4, 1, 6, 3, 5)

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
        "T_plus_all_raw", "T_minus_all_raw", "X_moves_single", "X_moves_single_fast",
        "is_M_rigid", "is_M0_rigid", "verify_lean_transcript",
    }
    tree = ast.parse(VERIFY.read_text(encoding="utf-8"), filename=str(VERIFY))
    body = [
        node for node in tree.body
        if isinstance(node, ast.FunctionDef) and node.name in names
    ]
    ns = {
        "itertools": itertools,
        "math": math,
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


# ---------- Enumeration ----------

def canonical_words(n):
    for permutation in itertools.permutations(range(1, n)):
        yield (0,) + permutation


def enumerate_rigid(n):
    return [p for p in canonical_words(n) if is_M_rigid(p)]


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

def verify_nonincreasing_closure(start):
    """Check every orbit and every successor in the supplement's closure table."""
    # Representative, orbit size, exchange destinations, deletion destinations.
    rows = {
        "A": ((0, 1, 5, 9, 12, 2, 4, 6, 10, 3, 7, 11, 8), 26, "CD", "B"),
        "C": ((0, 1, 4, 6, 10, 3, 7, 11, 8, 12, 2, 5, 9), 26, "A", "F"),
        "D": ((0, 1, 5, 7, 10, 2, 4, 6, 11, 8, 12, 3, 9), 26, "A", "G"),
        "B": ((0, 1, 3, 5, 9, 2, 6, 10, 7, 4, 8), 22, "", "E"),
        "F": ((0, 1, 4, 8, 3, 5, 9, 2, 6, 10, 7), 22, "", "E"),
        "G": ((0, 2, 4, 7, 10, 1, 8, 3, 5, 9, 6), 22, "", ""),
        "E": ((0, 2, 6, 1, 7, 4, 8, 3, 5), 9, "", ""),
    }
    orbits = {label: dihedral_orbit(row[0]) for label, row in rows.items()}
    label_of = {word: label for label, orbit in orbits.items() for word in orbit}
    assert label_of[start] == "A" and label_of[CANDIDATE] == "E"
    reached = set()
    pending = ["A"]
    while pending:
        label = pending.pop()
        if label in reached:
            continue
        reached.add(label)
        rep, size, expected_x, expected_d = rows[label]
        orbit = orbits[label]
        assert min(orbit) == rep and len(orbit) == size
        exchanges = {label_of[v] for u in orbit for v in C["X_moves_single"](u)}
        deletions = {label_of[v] for u in orbit for v in T_minus_all_raw(u)}
        assert exchanges == set(expected_x) and deletions == set(expected_d), label
        pending.extend((exchanges | deletions) - reached)
    assert reached == rows.keys()
    counts = Counter(map(len, label_of))
    assert counts == {13: 78, 11: 66, 9: 9}
    return dict(counts)


def figure_eight_insertion_layers():
    """Enumerate exact insertion counts through four, with a thirteen-petal cap."""
    seeds = {CANDIDATE}
    counts = []
    rotations = [canon(tuple((x + j) % 7 for x in TARGET_41)) for j in range(7)]
    for k in range(5):
        seen = set(seeds)
        pending = list(seen)
        while pending:
            p = pending.pop()
            n = len(p)
            successors = X_moves_single_fast(p) | T_minus_all_raw(p) | {
                canon(tuple((x + 1) % n for x in p)),
                canon(tuple(n - 1 - x for x in reversed(p))),
            }
            pending.extend(successors - seen)
            seen.update(successors)
        counts.append(dict(Counter(map(len, seen))))
        if k == 3:
            seven = {p for p in seen if len(p) == 7}
            assert seven == dihedral_orbit(TARGET_41) == set(rotations)
        if k < 4:
            seeds = {v for u in seen if len(u) + 2 <= 13 for v in T_plus_all_raw(u)}
    assert counts == [{9: 9}, {9: 9, 11: 1584}, {9: 9, 11: 1628, 13: 240786},
                      {7: 7, 9: 171, 11: 2002, 13: 252902},
                      {7: 14, 9: 1503, 11: 45375, 13: 388492}]
    assert canon(tuple(6 - x for x in reversed(TARGET_41))) == rotations[6]
    seven = {p for p in seen if len(p) == 7}
    orbits = sorted((rep, len(orbit)) for rep, orbit in orbit_representatives(seven))
    new_rep = (0, 2, 5, 3, 1, 6, 4)
    assert orbits == [(TARGET_41, 7), (new_rep, 7)]
    C["verify_lean_transcript"](TARGET_41, [
        ("tPlus", 0, 0, True), ("rot",), ("sym",), ("cyc", 8),
        ("xMove", 4, 7), ("cyc", 6), ("tMinus",), ("cyc", 2),
    ], new_rep, max_bound=9)
    return counts, rotations, orbits


def bfs_bounded(start, max_petals):
    if len(start) > max_petals:
        return {}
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
    """Find a bounded path to the target orbit, allowing dihedral symmetry steps."""
    if max(len(start), len(target)) > max_petals:
        return {"found": False, "states": 0, "seconds": 0.0}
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

    words_by_n = {n: math.factorial(n - 1) for n in (5, 7, 9)}
    rigid = {n: enumerate_rigid(n) for n in (5, 7, 9)}
    assert [len(rigid[n]) for n in (5, 7, 9)] == [2, 46, 2530]
    a9 = sum(not C["has_T_minus_mod"](p) for p in canonical_words(9))
    direct9 = sum(C["is_M0_rigid"](p) for p in canonical_words(9))
    assert (a9, a9 - len(rigid[9]), direct9) == (3106, 576, 3208)

    # Candidate lower bound and exact transcript.
    orbit = dihedral_orbit(CANDIDATE)
    insertion_layer = set().union(*(T_plus_all_raw(word) for word in orbit))
    insertion_with_x = sum(bool(X_moves_single_fast(word)) for word in insertion_layer)
    insertion_bad_tminus = sum(
        not T_minus_all_raw(word).issubset(orbit) for word in insertion_layer
    )
    assert is_M_rigid(CANDIDATE) and len(orbit) == 9
    assert canon(tuple(8 - x for x in CANDIDATE)) not in orbit
    assert len(insertion_layer) == 1458
    assert insertion_with_x == 0 and insertion_bad_tminus == 0

    reachable_11 = bfs_bounded(CANDIDATE, 11)
    assert len(reachable_11) == 1593
    assert not any(len(word) == 7 for word in reachable_11)

    w = C["verify_lean_transcript"](CANDIDATE, PATH_OPS[:2], max_bound=13)
    assert w == (0, 4, 8, 1, 5, 7, 9, 12, 2, 6, 10, 11, 3)
    C["verify_lean_transcript"](w, PATH_OPS[2:], TARGET_41, max_bound=13)
    nonincreasing_counts = verify_nonincreasing_closure(w)
    v = (0, 7, 3, 5, 1, 6, 8, 2, 4)
    exchanged = (0, 7, 8, 2, 4, 1, 6, 3, 5)
    assert exchanged in C["X_moves_single"](v) and TARGET_41 in T_minus_all_raw(exchanged)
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

    layer_counts, seven_endpoints, fourth_orbits = figure_eight_insertion_layers()
    summary = {
        "canonical_words": {str(n): words_by_n[n] for n in (5, 7, 9)},
        "rigid_counts": {str(n): len(rigid[n]) for n in (5, 7, 9)},
        "nine_petal_counts": {"A": a9, "R": len(rigid[9]), "R0": direct9,
                              "A_intersect_B": a9 - len(rigid[9])},
        "thirteen_petal_figure_eight": {
            "word": w,
            "nonincreasing_counts_by_size": nonincreasing_counts,
            "excess_M": 0,
        },
        "candidate": {
            "word": CANDIDATE,
            "counts_by_size_after_exactly_0_1_2_insertions": layer_counts[:3],
            "after_3_insertions_cap_13": {
                "counts_by_size": layer_counts[3],
                "seven_petal_endpoints_by_height_shift_of_target": seven_endpoints,
            },
            "after_4_insertions_cap_13": {
                "counts_by_size": layer_counts[4],
                "seven_petal_orbits": [{"representative": rep, "size": size}
                                       for rep, size in fourth_orbits],
            },
            "M_rigid": True,
            "dihedral_orbit_size": len(orbit),
            "Tplus_orbit_size": len(insertion_layer),
            "Tplus_states_with_X": insertion_with_x,
            "BFS_le11_states": len(reachable_11),
            "path_max_petals": max(map(len, search13["path"])),
            "path_states_when_found": search13["states"],
            "target_word": TARGET_41,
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
