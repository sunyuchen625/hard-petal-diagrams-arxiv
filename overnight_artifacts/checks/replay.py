"""Replay the finite witnesses in B2 with the definition and no search code."""
from ast import literal_eval
from pathlib import Path
from runpy import run_path

ns = run_path('scripts/verify_overnight_doubling.py')
replay, linear, determinant = [ns[name] for name in ('replay', 'linear', 'determinant')]
completed = []
for line in Path('overnight_artifacts/logs/B2.log').read_text().splitlines():
    if line.startswith("k "):
        _, k, branch, _ = line.split(maxsplit=3)
        k = int(k)
        cap = 4*k+5
        n = 4*k+(1 if branch == 'pos' else 3)
        prefix = (f'I-(0,2) I-({2*k+1},3) X(6,4,{4*k+3}) D{4*k+2} D{4*k+1}' if branch == 'pos'
                  else f'I-({2*k+2},0) X(0,1,{4*k+3}) D{4*k+2} D{4*k+1}')
        p = replay(linear(n), prefix, cap)
    elif line and not line.startswith("no path"):
        steps, word = line.split(' (')
        p = replay(p, steps.replace('RD0','R D0'), cap)
        assert p == literal_eval('('+word)
        if len(p)==2*k+3:
            assert determinant(p) == 2*k+1
            completed.append(n)
            print(n, 'cap', cap, 'length', len(p), 'Fox', determinant(p), p)
assert completed == [15,13,19,17,23,21,27,25,29]
p = (0,4,10,6,9,7,11,13,15,17,1,5,3,8,12,14,16,18,2)
q = replay(p, 'I-(8,14) X(14,12,15) D11 I-(8,8)', 21)
assert abs(q.index(11)-q.index(12)) not in (1, len(q)-1)
print('B3: 11 and 12 are separated at', q)
