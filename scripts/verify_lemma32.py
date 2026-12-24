"""Audit the grid reading of Lemma 3.2 and its archived Lean dependency graph.

This checks the two sign conventions and closure at finite sizes. It is not a
substitute for the ambient-isotopy proof or for a fresh Lean kernel replay.
"""
from collections import defaultdict
from hashlib import sha256
import lzma
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "overnight_artifacts/medjm-lean/verification"


if not __debug__:
    raise SystemExit("Please enable assertions.")


def grid(k, sign):
    n = 4 * k + (1 if sign == 1 else 3)
    d = (n + 1) // 2
    # Build from traversal order. An edge starts at row r and ends at r+2.
    starts, ends = {}, {}
    for j in range(n):
        row = 2 * j % n
        starts[row] = ends[(row + 2) % n] = j * d % n
    cut = {starts[n - 2], starts[n - 1]}
    assert cut == {ends[0], ends[1]} and len(cut) == 2
    active = cut.copy()
    letters = []
    for row in range(n):
        left, right = ends[row], starts[row]
        active.remove(left)
        other, = active
        assert (left, other, right) == tuple(ends[(row + j) % n] for j in range(3))
        assert (right - left) % n == d
        assert (other - left) % n == (n - k if sign == 1 else k + 1)
        # Looking along -z the row at z=0 passes over the rail at z=1.
        if left > other > right:
            letters.append(1)
        elif left < other < right:
            letters.append(-1)
        else:
            assert (left < other) == (right < other)
        active.add(right)
    assert active == cut
    assert letters == [sign] * (2 * k + 1), (n, letters)
    return n


# The revision relocated the fixed cuts and crossing array. Restore just
# the four documented comment lines when comparing to the old proof graph.
MOVED_HEADERS = {
    "lean/HardPetalProofs/ShieldCode.lean": (
        "/-! Interpreter for the four fixed-cut certificates in §4.",
        "/-! Interpreter for the four fixed-cut certificates printed in S1."),
    "lean/HardPetalProofs/ShieldCertificates.lean": (
        "/-! Kernel evaluation of the original fixed-cut paths for §4, including every",
        "/-! Kernel evaluation of the S1 fixed-cut paths, including every"),
    "lean/HardPetalProofs/TriplePaths.lean": (
        "/-! Fixed-cut paths printed in the proof of Theorem 1.5. Compare ShieldCertificates",
        "/-! Shorter fixed-cut paths printed in S1. Compare ShieldCertificates"),
    "lean/MedJM/ArrayInput.lean": (
        "/- Unnumbered arrays of Sections S1–S3 in both editions.",
        "/- Unnumbered arrays of Sections 3 and S1–S3 in both editions."),
}


def archived_hash(path):
    source = (ROOT / path).read_bytes()
    if path in MOVED_HEADERS:
        current, prior = MOVED_HEADERS[path]
        lines = source.splitlines(keepends=True)
        assert lines[2] == (current + "\n").encode(), path
        lines[2] = (prior + "\n").encode()
        source = b"".join(lines)
    return sha256(source).hexdigest()


def archived_route():
    for line in (REPORT / "sources.sha256").read_text().splitlines():
        digest, path = line.split("  ", 1)
        if path.endswith(".lean"):
            assert archived_hash(path) == digest, path
    file = "References.tsv.xz"
    expected, = (s.split()[0] for s in (REPORT / "evidence.sha256").read_text().splitlines()
                 if s.endswith(file))
    assert sha256((REPORT / file).read_bytes()).hexdigest() == expected
    edges = defaultdict(set)
    with lzma.open(REPORT / file, "rt") as f:
        for line in f:
            _, name, _, body = line.rstrip("\n").split("\t")
            edges[name].update(body.split())
    root = "HardPetal.Article.lemma32"
    seen, todo = {root}, [root]
    while todo:
        for child in edges[todo.pop()] - seen:
            seen.add(child)
            todo.append(child)
    for name in ("Warp.manuscript32", "Warp.CompactSphere.lemma32", "Warp.original",
                 "Warp.doubling", "Warp.Linear.raw_eq", "Warp.Linear.reading",
                 "Warp.Loom.to_closed", "Warp.Loom.wrap", "Warp.Loom.slant",
                 "Warp.Loom.sort", "Warp.Loom.trim", "Warp.stretch_route",
                 "Vertical.matching_lifts", "Vertical.envelope", "Vertical.separates"):
        assert "HardPetal." + name in seen, name
    print("Archived proof bodies reach the grid, lane moves, signed word and PL extension.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    archived_route()
    rows = sum(grid(k, sign) for k in range(1, 513) for sign in (1, -1))
    print(f"Both branches for k=1..512, {rows:,} rows, cuts and signed letters agree.")
