"""Finite stress tests for block substitution. Run with python3 -I at the root.

No test assumes that an internal word is minimal.  We check the stronger
one-step assertion for all tested words with no common circular adjacency,
including words that have an exchange.  Replay uses the printed move rules.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise SystemExit('Please enable assertions.')
assert __debug__
folder = Path(__file__).parent
ops = run_path(str(folder / 'verify_overnight_manuscript.py'))
cut, move, omega = (ops[f] for f in ('cut', 'move', 'omega'))
witnesses = run_path(str(folder / 'verify_overnight_petaluma.py'))['witnesses']


def gap_free(q):
    return all((a-b) % len(q) not in (1, len(q)-1)
               for a,b in zip(q, q[1:] + q[:1]))


def free_words(n):
    for t in permutations(range(1,n)):
        p = (0,) + t
        if gap_free(p):
            yield p


def inflate(q, v, p):
    r = len(p)-1
    return tuple(y for a in q for y in
                 (tuple(v+x for x in p) if a == v else (a+r*(a>v),)))


def starts(q):
    """Starting labels of the two transpositions in any height cut."""
    for x, a, mask in witnesses(q):
        assert mask
        yield tuple(sorted((x, (x+a+2) % len(q))))


def compression():
    rng = Random(746665)
    # Rotate the height circle of the host so that the chosen vertex is 0.
    # Use every linearization in the inner word at lengths 5 and 7.
    hosts = [q for n in (5,7) for q in free_words(n) if not list(starts(q))]
    assert Counter(map(len,hosts)) == {5:2, 7:46}
    hosts += [omega(m) for m in (9,11,13,15,17,19,21,23)]
    assert all(gap_free(q) and not list(starts(q)) for q in hosts)
    tested = Counter()
    for n in (5,7,9):
        words = list(free_words(n))
        if n == 9:
            words = rng.sample(words, 360)
        for w in words:
            inner = set(starts(w))
            for i in range(n):
                p = w[i:] + w[:i]
                for q in hosts:
                    v = 0 if len(q) < 9 else rng.randrange(len(q))
                    y = inflate(q,v,p)
                    assert gap_free(y)
                    tested['products'] += 1
                    for a,b in starts(y):
                        assert v <= a < b < v+n-1, (q, v, p, a, b)
                        assert (a-v,b-v) in inner
                        z = {a:a+1, a+1:a, b:b+1, b+1:b}
                        y1 = tuple(z.get(x,x) for x in y)
                        new_p = tuple(z.get(x+v,x+v)-v for x in p)
                        assert y1 == inflate(q,v,new_p)
                        tested['exchanges'] += 1
    assert tested['exchanges'] > 0
    print('Compression', dict(tested), flush=True)


def reduction(n):
    # Track the strands by their ORIGINAL heights. Negative IDs are inserted.
    q = omega(n)
    path = ['I+%s,6' % (q.index(2)+1), 'X6,4,7','D3','X5,3,6',
            'D4','D2','D1','D1']
    if n <= 15:
        path += {9:[], 11:['D0'], 13:['D0','D0'], 15:['D0','D2','D1']}[n]
    else:
        path += ['D0'] + ['R','D0']*((n-15)//2) + ['D1','D0']
    history = [list(range(n))]
    touched = set()
    for op in path:
        labels = history[-1].copy()
        if op[0] == 'I':
            labels[6:6] = [-1,-2]
        elif op[0] == 'X':
            _,a,b = map(int, op[1:].split(','))
            for u in (a,b):
                touched.update(labels[u:u+2])
                labels[u:u+2] = labels[u:u+2][::-1]
        elif op[0] == 'D':
            m = int(op[1:])
            del labels[m:m+2]
        else:
            assert op == 'R'
            labels = labels[-1:] + labels[:-1]
        q = move(q, op)
        assert len(q) == len(labels)
        history.append(labels)
    assert q == (0,)
    v, = history[-1]
    assert v >= 0 and v not in touched
    assert v == {9:0, 11:10, 13:12, 15:10}.get(n, (n+13)//2)
    return path, [labels.index(v) for labels in history]


def lift(n, p, path, heights):
    q = omega(n)
    r = len(p)-1
    y = cut(inflate(q,heights[0],p))
    peak = len(y)
    for v,u,op in zip(heights,heights[1:],path):
        def old(x):
            assert x != v
            return x+r*(x>v)
        if op[0] == 'I':
            j = y.index(old(2))+1
            y = move(y, f'I+{j},{6+r*(6>v)}')
        elif op[0] == 'D':
            m = int(op[1:])
            assert m+1 != v
            y = move(y, f'D{old(m)}')
        elif op[0] == 'X':
            h,a,b = map(int, op[1:].split(','))
            new_h = old(h) if h != v else v+p[0]
            y = move(y, f'X{new_h},{old(a)},{old(b)}')
        else:
            assert op == 'R'
            for _ in range(len(p) if v == len(q)-1 else 1):
                y = move(y, 'R')
        peak = max(peak,len(y))
        q = move(q,op)
        assert y == cut(inflate(q,u,p)), (n,p,op,q,u,y)
    assert y == cut(p) and peak == n+r+2


def lift_fixed_cut(n,p,path,heights):
    """Re-cut every intermediate word at its surviving strand.
    The lifted word y uses only insertions, exchanges and deletions.
    The old word q also tracks the rotations of the printed reduction.
    """
    q=omega(n)
    r=len(p)-1
    def target(v):
        return cut(inflate(tuple((a-v)%len(q) for a in q),0,p))
    y=target(heights[0])
    peak=len(y)
    trace=[]
    for v,u,op in zip(heights,heights[1:],path):
        def label(x):
            assert x!=v
            return (x-v)%len(q)+r
        if op.startswith('I+'):
            assert v==0 or v>=10
            lower=label(6)
            assert lower==label(5)+1
            actual=f'I+{y.index(label(2))+1},{lower}'
        elif op.startswith('X'):
            h,a,b=map(int,op[1:].split(','))
            assert [label(x) for x in range(a,b+2)]==list(range(label(a),label(a)+5))
            actual=f'X{label(h)},{label(a)},{label(b)}'
        elif op.startswith('D'):
            a=int(op[1:])
            assert label(a+1)==label(a)+1
            actual=f'D{label(a)}'
        else:
            assert op=='R'
            actual=None
        if actual:
            assert actual[0] in 'IXD'
            y=move(y,actual)
            trace.append(actual)
            peak=max(peak,len(y))
        q=move(q,op)
        assert y==target(u)
        assert cut(y,p[0])[:len(p)]==p
    assert Counter(op[0] for op in trace)=={'I':1,'X':2,'D':(n+1)//2}
    assert y==cut(p) and peak==n+r+2
    return trace


def lifting():
    rng = Random(70134)
    patterns = [(0,), (0,2,4,1,3), (0,2,4,1,6,3,5), (0,4,8,1,5,7,2,6,3)]
    count = 0
    for n in range(9,202,2):
        path, heights = reduction(n)
        if n <= 15:
            print('Omega',n,'survivor',heights[0])
            assert heights[0] == {9:0,11:10,13:12,15:10}[n]
        for p in patterns + [tuple(rng.sample(range(m),m)) for m in (5,9,13,23)]:
            lift(n,p,path,heights)
            no_rot=lift_fixed_cut(n,p,path,heights)
            # Compress the initial I X D to one size-preserving move.
            assert ''.join(op[0] for op in no_rot[:3])=='IXD'
            assert all(op[0] in 'XD' for op in no_rot[3:])
            if n<=19 and p==patterns[1]:
                print('M0 cut before survivor',n,p,no_rot)
            count += 1
    assert count==776
    print('One-insertion lifts to prescribed endpoints', count)
    print('Matching lifts with fixed block labels using only I X D',count)


def after_insertion():
    """The block invariant concerns the interval before the first insertion."""
    host = omega(9)
    p = (0,2,4,1,3)
    y = cut(inflate(host,0,p))
    z = move(move(y, 'I+0,0'), 'I-1,2')
    assert z[:5] == (0,3,2,1,4)
    assert z[4:9] == tuple(x+4 for x in p)
    changed = move(z, 'X0,1,3')
    assert changed[:5] == (0,4,1,2,3)
    assert set(changed[4:9]) == {3,5,6,7,8}


if __name__ == '__main__':
    after_insertion()
    lifting()
    compression()
    print('[OK] Host contraction, internal exchanges and lifted reductions.')
