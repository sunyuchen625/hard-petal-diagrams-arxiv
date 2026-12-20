"""Observe the unchanged verifier immediately after each worklist is exhausted.

Run at the repository root.  No source rewriting or assignment to the
verifier's variables is used.  Retain its own checks of endpoint orbits,
the transcript and all five rows.  The observation point is pinned by
both the line number and the statement.
"""
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit('Assertions are required.')

source=Path('scripts/verify_small_n.py')
point=143
assert source.read_text().splitlines()[point-1].strip() == 'counts.append(dict(Counter(map(len, seen))))'
layers=run_path(str(source))['figure_eight_insertion_layers']
sizes=[]


def observe(frame, event, arg):
    if event=='line' and frame.f_lineno==point:
        state=frame.f_locals
        i=state['k']
        assert i==len(sizes) and not state['pending']
        seen=state['seen']
        sizes.append(len(seen))
        print('Python',i,len(seen),flush=True)
        prefix=bytes([48+i,32])
        for word in seen:
            assert all(type(x) is int and 0<=x<13 for x in word)
            stream.write(prefix+bytes(x+65 for x in word)+b'\n')
    return observe


def enter(frame, event, arg):
    if frame.f_code is layers.__code__:
        return observe


assert sys.gettrace() is None
with Path(sys.argv[1]).open('xb') as stream:
    sys.settrace(enter)
    try:
        counts,_,_=layers()
    finally:
        sys.settrace(None)
assert [sum(row.values()) for row in counts]==sizes
assert len(sizes)==5 and sum(sizes)==934491
print('Python row counts and endpoint checks passed',counts)
