"""Translate the archived B2 paths to explicit Lean StepWitness certificates.

From the project root, pass a fresh output directory. No search is performed.
The old replay.py is an independent interpreter. The Lean certificate checks the
actual moves, including all changes of cut, and never imports an external axiom.
"""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import re
import sys
from textwrap import wrap

if not __debug__:
    raise SystemExit('Assertions required.')
archive = Path('overnight_artifacts/logs/B2.log')
assert sha256(archive.read_bytes()).hexdigest() == '9ffb91fe38636097381cc0cedfbf22e1580abc5b914eaa6d17c83fefb20c4f1e'
out = Path(sys.argv[1])
out.mkdir(exist_ok=True)


def linear(length):
    return [2*i % length for i in range(length)]


def translate(start, steps, cap):
    word = list(start)
    trace = []
    high = len(word)

    def cycle(i):
        if i:
            trace.append(f'.cyc {i}')
            word[:] = word[i:] + word[:i]

    def spin():
        trace.append('.rot')
        word[:] = [(v+1) % len(word) for v in word]

    for step in steps.replace('RD0', 'R D0').split():
        assert re.fullmatch(r'R|D\d+|I[+-]\(\d+,\d+\)|X\(\d+,\d+,\d+\)', step)
        args = [int(x) for x in re.findall(r'[0-9]+', step)]
        size = len(word)
        if step == 'R':
            spin()
        elif step[0] == 'I':
            i, h = args
            assert i <= size and h <= size
            rev = step[1] == '-'
            trace.append(f'.tPlus {i} {h} {str(rev).lower()}')
            word[:] = [v + 2 * (v >= h) for v in word]
            word[i:i] = [h+rev, h+1-rev]
        elif step[0] == 'D':
            h, = args
            i, = [i for i in range(size) if {word[i-1],word[i]} == {h,h+1}]
            cycle((i-1) % size)
            trace.append('.tMinus')
            word[:] = [v-2*(v>h) for v in word[2:]]
        else:
            h, left, right = args
            cycle(word.index(h))
            if size-1 in (left,right):
                spin()
                m, w = sorted([(left+1) % size,(right+1) % size])
            else:
                m, w = sorted([left,right])
            assert m+2 <= w < size-1
            pairs = {frozenset(word[i:i+2]) for i in range(1,size,2)}
            assert {frozenset((m,w+1)),frozenset((m+1,w))} <= pairs
            interval = set(range(m+2,w))
            assert all(len(pair & interval) != 1 for pair in pairs)
            trace.append(f'.xMove {m} {w}')
            switch = {m:m+1,m+1:m,w:w+1,w+1:w}
            word[:] = [switch.get(v,v) for v in word]
            if size-1 in (left,right):
                for _ in range(size-1):
                    spin()
        cycle(word.index(0))
        assert len(word) % 2 and sorted(word)==list(range(len(word)))
        high = max(high,len(word))
        assert high <= cap
    return word,trace,high


lines = ['import HardPetal.LinearFamily', '', 'open HardPetal', 'namespace ArchivedPaths',
         'set_option maxRecDepth 16384', 'set_option maxHeartbeats 8000000', '']
names = []
destinations = {9:[0,2,5,1,4,6,3]}


def certify(name, start, source, finish, target, cap, steps):
    reached, trace, peak = translate(start, steps, cap)
    assert reached == finish and peak == cap
    print(name, len(start), 'peak', cap, 'target', len(finish), 'Lean steps', len(trace))
    lines.append(f'theorem {name} : ReachableBounded {cap} {source} {target} := by')
    lines.append(f'  exact reachable_of_verifyTranscriptB {cap} {source} {target}')
    lines.extend(wrap('['+', '.join(trace)+']', width=105, break_long_words=False,
                      initial_indent='    ', subsequent_indent='      '))
    lines.append('    (by decide +kernel)')
    lines.append('')
    names.append(name)


groups = {}
for line in archive.read_text().splitlines():
    if line.startswith('k '):
        _, raw, branch, _ = line.split(maxsplit=3)
        k = int(raw)
        assert branch in ('W','pos')
        n = 4*k + (1 if branch=='pos' else 3)
        cap = 4*k+5
        assert n not in groups
        groups[n] = []
        steps = (f'I-(0,2) I-({2*k+1},3) X(6,4,{4*k+3}) D{4*k+2} D{4*k+1}' if branch=='pos'
                 else f'I-({2*k+2},0) X(0,1,{4*k+3}) D{4*k+2} D{4*k+1}')
    elif line == 'no path found':
        assert n == 31 and not groups[n]
    elif line:
        more, word = line.split(' (')
        steps += ' '+more
        finish = list(literal_eval('('+word))
        assert translate(linear(n), steps, cap)[0] == finish
        groups[n].append(finish)
        if len(finish) == 2*k+3:
            assert n not in destinations
            destinations[n] = finish
            certify(f'linear{n}', linear(n), f'(linearWord {n//2})', finish,
                    str(finish), cap, steps)

assert set(groups) == set(range(13,32,2)) and not groups[31]
assert set(destinations) == {9,*range(13,30,2)}
assert all(groups[n][-1] == destinations[n] for n in range(13,30,2))
for k in range(2,10):
    n = 4*k-7
    p = [*range(0,4*k-3,2),1,4*k-3,4*k-1,*range(3,4*k-4,2),4*k,4*k-2]
    cap = 4*k+3
    steps = (f'I+({4*k-1},{4*k-3}) X({4*k},{4*k-2},{4*k+1}) D{4*k} '
             f'X({4*k},0,{4*k-2}) D{4*k-3} D1 D{4*k-5} D0')
    certify(f'perturb{2*k}', p, str(p), linear(n), f'(linearWord {n//2})', cap, steps)
    if k>=4:
        dest = destinations[n]
        assert len(dest)==2*k-1
        name = f'continued{2*k}'
        sub = 'L9_reduces' if n==9 else f'linear{n}'
        lines.append(f'theorem {name} : ReachableBounded {cap} {p} {dest} :=')
        lines.append(f'  perturb{2*k}.trans (ReachableBounded.mono (by decide) {sub})')
        lines.append('')
        names.append(name)

assert len(names)==len(set(names))==23
lines += ['#print axioms '+n for n in names] + ['', 'end ArchivedPaths', '']
data = '\n'.join(lines)
assert not re.search(r'\b(axiom|sorry|admit|native_decide)\b', data)
with (out/'ArchivedPaths.lean').open('x') as f:
    f.write(data)
print('Nine archived paths, eight perturbations and six compositions.')
print('No claim from the failed search at 31.')
