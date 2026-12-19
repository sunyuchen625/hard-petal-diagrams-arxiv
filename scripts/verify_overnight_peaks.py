"""Seven moves for L_(4k+1) and height-run shortening, with two move readers."""
from itertools import chain
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit('Please enable assertions.')
assert __debug__
folder = Path(__file__).parent
rules = run_path(str(folder / 'verify_overnight_manuscript.py'))
replay = run_path(str(folder / 'verify_overnight_doubling.py'))['replay']
by_runs = run_path(str(folder / 'verify_overnight_chords.py'))['by_runs']


def trace(p, steps, cap):
    peak = len(p)
    for step in steps.split():
        q = rules['move'](p,step)
        assert q == replay(p,step,cap)
        p = q
        peak = max(peak,len(p))
    return p,peak


def seven(k):
    n = 4*k+1
    prefix = f'I-(0,2) I+({2*k+2},1) X(2,0,3) X(6,4,{4*k+3})'
    q,peak = trace(rules['linear'](n), prefix+f' D{4*k+2} D{4*k+1} D3',n+4)
    assert peak == n+4 and len(q) == n-2
    assert q == (0,2,*range(5,4*k-2,2),1,*range(4,4*k,2),3)
    assert not list(by_runs(q))
    return q


def runs(p,h):
    a = tuple(range(h,len(p),2))
    b = tuple(range(h+1,len(p),2))
    at = p.index(h)
    bt = p.index(h+1)
    assert (p+p)[at:at+len(a)] == a
    assert (p+p)[bt:bt+len(b)] == b
    d = (at-bt) % len(p)
    assert d%2
    return d


def shorten(p,h,cap):
    while len(p)-h >= 5:
        n = len(p)
        d = runs(p,h)
        j = p.index(h+3)+1
        ops = f'I-({j},{h}) X({h+3},{h+1},{h+4}) D{h+5} D{h+3}'
        q,peak = trace(p,ops,cap)
        assert peak == n+2 and len(q) == n-2
        # The bottom h entries are untouched. The two ranges change places.
        def image(x):
            if x < h:
                return (x,)
            if x == h:
                return (h+1,)
            if x == h+1:
                return (h+2,h)
            if x < h+5:
                return ()
            return (x-2,)
        assert q == tuple(chain.from_iterable(image(x) for x in p))
        h += 3
        if len(q)-h >= 2:
            assert runs(q,h) == n-d-1
        p = q
    return p


def check(k):
    cap = 4*k+5
    start = rules['linear'](4*k+3)
    w,peak = trace(start, f'I-({2*k+2},0) X(0,1,{4*k+3}) D{4*k+2} D{4*k+1}',cap)
    assert peak == cap and len(w) == cap-4
    a = shorten(w,3,cap)
    assert len(a) == 4*k+1-2*((4*k-2)//5) == 2*k+3+2*((k+1)//5)
    if k == 1:
        return a, rules['linear'](5)
    short = seven(k)
    if k == 2:
        return a,short
    ops = (f'I-(0,2) I-({2*k+1},3) X(6,4,{4*k+3}) D{4*k+2} D{4*k+1} '
           f'I+({2*k+1},2) X(2,0,3) X(10,0,8) D9 D8')
    v,peak = trace(rules['linear'](4*k+1),ops,cap)
    assert peak == cap and v == (0,*range(8,4*k,2),7,5,2,4,1,*range(9,4*k-2,2),6,3)
    # A tempting continuation of this ten-step prefix fails. Its odd-distance
    # premise is false and the proposed two distinguished pairs cannot occur.
    assert (v.index(8)-v.index(9)) % len(v) == 2*k-2
    if k >= 4:
        u,_ = trace(v,f'I-({v.index(11)+1},8)',cap)
        assert (11,9,12) not in rules['exchanges'](u)
    return a,short


if __name__ == '__main__':
    print('k  peak  short(4k+3)  short(4k+1)  minimum')
    for k in range(1,41):
        a,b = check(k)
        print(k,4*k+5,len(a),len(b),2*k+3)
    print('[OK] Both first decreases at the lower bound (L5 minimal).')
    print('[OK] Run shortening for 4k+3. A proposed 4k+1 continuation is invalid.')
