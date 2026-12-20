"""Optional regeneration check for the nine-petal bit columns.

No Python result enters Lean's trust base. The original 120 buckets and
the exchange predicates are checked in SmallCensus and Lanes.Nine.
"""
from itertools import accumulate
from pathlib import Path


def permutations(p):
    """Matches List.permutations', inserting the head from left to right."""
    if not p:
        yield []
        return
    for tail in permutations(p[1:]):
        for k in range(len(tail) + 1):
            yield tail[:k] + p[:1] + tail[k:]


def exchange(q):
    pairs = [tuple(sorted((q[i], q[i+1]))) for i in range(1, 9, 2)]
    for a, b in pairs:
        if b - a < 3 or (a+1, b-1) not in pairs:
            continue
        if all((a+2 <= x < b-1) == (a+2 <= y < b-1) for x, y in pairs):
            return True
    return False


def hit(p):
    for shift in range(9):
        r = [(x + shift) % 9 for x in p]
        for q in (r, [8-x for x in reversed(r)]):
            if any(exchange(q[i:]+q[:i]) for i in range(9)):
                return True
    return False


def render():
    words = [[0]+p for p in permutations(list(range(1, 9)))]
    rows = [p for p in words if all((x-p[i-1]) % 9 not in (1, 8)
                                    for i, x in enumerate(p))]
    hits = sum(hit(p) << i for i, p in enumerate(rows))
    seeds = list(permutations(list(range(4, 9))))
    keys = [[x for x in p if x >= 4] for p in rows]
    widths = [keys.count(seed) for seed in seeds]
    offsets = list(accumulate(widths, initial=0))
    if (len(words), len(rows), hits.bit_count(), offsets[-1]) != (40320, 3106, 576, 3106):
        raise ValueError("census mismatch")

    def column(j, b):
        return hex(sum(((p[j] >> b) & 1) << i for i, p in enumerate(rows)))

    data = ',\n'.join('   ['+',\n    '.join(column(j, b) for b in range(4))+']'
                      for j in range(9))
    return (f'def table : Table := ⟨{len(rows)},[\n{data}\n  ],[]⟩\n\n'
            f'def hits : Nat := {hex(hits)}\n\n'
            f'def offsets : List Nat := {offsets[:-1]}\n\n')


if __name__ == '__main__':
    src = Path(__file__).resolve().parent.parent/'HardPetal/Lanes/Nine.lean'
    text = src.read_text()
    if text[text.index('def table :'):text.index('theorem good')] != render():
        raise SystemExit("Nine.lean differs from regenerated hints")
    print("Nine.lean agrees with regenerated words, flags and offsets.")
