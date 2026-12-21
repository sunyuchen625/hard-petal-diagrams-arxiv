"""Check that changing one field in each selected claim breaks its proof term.

This is a regression test, not a proof of the negation of any modified claim.
Only type mismatches at the expected term count. The command is run on a
cleanly elaborated Guide.lean. The changed terms never enter the build.
"""
from pathlib import Path
import re
import subprocess
import sys

# The exact block and the proof term must both be present.
CASES = [
    ('1.1 peak', 'p.length + 4 ≤ t.peak', 'p.length + 6 ≤ t.peak', 'Trail.obstruction v h t d'),
    ('1.2 mirror', '(2*k+1) false', '(2*k+1) true', 'Space.theorem12.2.2.2.1 _ h'),
    ('1.3 threshold', '↔ 9 ≤ N', '↔ 7 ≤ N', 'Space.unknot o'),
    ('1.4 insertions', 't.peak=N+2 ∧ t.inserts=1', 't.peak=N+2 ∧ t.inserts=0', 'Trail.prescribed g m l o'),
    ('1.4 minimality', 'p.length ≤ q.length)', 'q.length ≤ p.length)', 'Trail.prescribed g m l o'),
    ('1.5 offset', '5*p.length+4 ≤ N', '5*p.length+2 ≤ N', 'Trail.arbitrary g l o'),
    ('1.5 lower bound', 'N+4≤s.peak', 'N+6≤s.peak', 'Trail.arbitrary g l o'),
    ('5.1 loss', '+ 3/(2*(N m)^2)))', '+ 5/(2*(N m)^2)))', 'PetalProbability.theorem51'),
    ('5.1 stability', '6/(N m)^2', '5/(N m)^2', 'PetalProbability.theorem51'),
    ('5.1 locked', 'C - Real.exp (-3)', 'C - Real.exp (-2)', 'PetalProbability.theorem51'),
    ('5.1 finite', '≤ 3/8*', '≤ 1/8*', 'PetalProbability.theorem51'),
]


def check(work, out):
    assert __debug__
    text = (work/'Guide.lean').read_text()
    header = ['import MedJMComplete', 'open HardPetal HardPetal.Petal HardPetal.Space',
              'open PetalProbability PetalProbability.Events Filter Asymptotics',
              'section', 'variable {p q : Word} {N k : ℕ}']
    positive = header.copy()
    targets = {}
    for name, src, dst, term in CASES:
        if name.startswith('5.1') and 'open Chance' not in header:
            header += ['end', 'section', 'open Chance']
            positive += ['end', 'section', 'open Chance']
        found = [x for x in text.split('\n\n') if '\n  '+term in x and src in x]
        assert len(found) == 1, name
        block = found[0]
        block = block[block.index('example '):].split('\nend')[0]
        assert block.count(src) == 1 and block.endswith('\n  '+term), name
        # Avoid reducing an entire torus or the power series for exp when
        # comparing unlike signs. Verify the positive copy under exactly
        # the same transparency setting before accepting any rejection.
        if name == '1.2 mirror':
            block = block.replace(':=\n  '+term, ':= by\n  with_reducible exact '+term)
        if name == '5.1 locked':
            block = block.replace(':=\n  '+term, ':= by\n  with_reducible exact '+term)
            block = (block.replace('prob (m:=m) (fun p => A p ∧ B p)', 'Events.loss m')
                     .replace('prob (m:=m) R', 'Events.rigid m')
                     .replace('prob (m:=m) A', 'Events.avoid m')
                     .replace('prob (m:=m) D', 'Events.stable m')
                     .replace('prob (m:=m) C', 'Events.locked m'))
            src, dst = 'm - Real.exp (-3)', 'm - Real.exp (-2)'
            assert block.count(src) == 1
        positive += block.splitlines()
        header += block.replace(src, dst).splitlines()
        targets[len(header)] = name
    control = work/'Positive.lean'
    control.write_text('\n'.join(positive+['end', '']))
    subprocess.run(['lean', '-j1', control.name], cwd=work, check=True)
    test = work/'Countercheck.lean'
    test.write_text('\n'.join(header+['end', '']))
    p = subprocess.run(['lean', '-j1', test.name], cwd=work, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out/'Countercheck.lean').write_text(test.read_text())
    (out/'countercheck-errors.txt').write_text(p.stdout)
    reports = re.findall(r'^Countercheck\.lean:(\d+):\d+: (.+)$', p.stdout, re.M)
    assert p.returncode == 1 and len(reports) == len(CASES), reports
    assert sorted(int(row) for row, _ in reports) == sorted(targets), reports
    for row, msg in reports:
        assert re.match(r'error: (Application t|T)ype mismatch', msg), (row, msg)
        print('Type mismatch as expected', row, targets[int(row)])
    print('Rejected', len(CASES), 'changed claims at the intended proof terms.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    check(*map(Path, sys.argv[1:]))
