"""Exercise all 13 Article statements in isolation, then change one field at a time.

The original terms must type check in the same context. Only type mismatches
at the selected terms count. These are regression tests, not disproofs of
alternate mathematical statements.
"""

from pathlib import Path
import re
import subprocess
import sys

TERMS = dict(theorem11='v h t d', theorem12='', theorem13='o', theorem14='g m l o',
             theorem15='g l o', lemma21='g l', lemma22='g l', lemma23='g l',
             lemma31='hk b', lemma32='hk b', lemma41='k u v', lemma42='v a u g b l',
             theorem51='')

CASES = [
    ('theorem11', 'p.length + 4 ≤ t.peak', 'p.length + 6 ≤ t.peak'),
    ('theorem12', 't.steps.length = 7', 't.steps.length = 6'),
    ('theorem12', '(2*k+1) false', '(2*k+1) true'),
    ('theorem12', 'Values (linearWord 7) 15 2', 'Values (linearWord 7) 15 4'),
    ('theorem13', '↔ 9 ≤ N', '↔ 7 ≤ N'),
    ('theorem14', 't.inserts = 1', 't.inserts = 2'),
    ('theorem15', '5*p.length+4 ≤ N', '5*p.length+2 ≤ N'),
    ('lemma21', 'v-u-2', 'v-u-1'),
    ('lemma21', 'u v+2*j)%p.length', 'u v+2*j+1)%p.length'),
    ('lemma21', 'Paired p.length j t', 'Paired p.length j (t+1)'),
    ('lemma22', '¬HasModUnitGap p', 'HasModUnitGap p'),
    ('lemma23', 'TPlusStep p u', 'TPlusStep u p'),
    ('lemma31', '3/4', '1/4'),
    ('lemma31', '7/4', '5/4'),
    ('lemma31', '(3,2)', '(2,3)'),
    ('lemma31', '(Arms.secondBottom l) 0', '(Arms.secondBottom l) l.g'),
    ('lemma31', '(Arms.firstTop b l) l.h', '(Arms.firstTop b l) l.g'),
    ('lemma32', 'replicate (2*k+1)', 'replicate (2*k+3)'),
    ('lemma32', '(Warp.over b)', '(!Warp.over b)'),
    ('lemma41', '3 ≤ k →', '2 ≤ k →'),
    ('lemma41', '5 ≤ k →', '4 ≤ k →'),
    ('lemma42', '1 ≤ t.inserts', '2 ≤ t.inserts'),
    ('theorem51', '3/8*', '1/8*'),
    ('theorem51', '9/(4*N m)', '7/(4*N m)'),
    ('theorem51', '≤ 3/N m', '≤ 2/N m'),
    ('theorem51', '6/(N m)^2', '4/(N m)^2'),
]


def check(work, out):
    source = (Path(__file__).resolve().parent.parent/'MedJM/Article.lean').read_text()
    assert re.findall(r'^theorem (\w+)', source, re.M) == list(TERMS)
    assert set(TERMS) == {case[0] for case in CASES}
    header = ['import Article', 'namespace HardPetal', 'open Petal Space Trail Omega Chords',
              'open ReturnGrid AmbientTriangle MedJM.Columns', 'section',
              'variable {p q : Word} {N : ℕ}']
    intact, changed, targets = header.copy(), header.copy(), {}
    for name, old, new in CASES:
        if name == 'theorem51' and 'end' not in intact:
            for doc in (intact, changed):
                doc.extend(['end', 'section', 'open PetalProbability PetalProbability.Events',
                            'open PetalProbability.Chance Asymptotics Filter'])
        s = source.split('theorem '+name+' ', 1)[1].split('\n\n', 1)[0]
        signature, proof = re.split(r' :=(?: by)?\n', s)
        assert proof.strip() and signature.count(old) == 1 and new != old, (name, old)
        end = '  with_reducible exact Article.'+name+(' '+TERMS[name] if TERMS[name] else '')
        for doc, text in ((intact, signature), (changed, signature.replace(old, new))):
            doc.extend(['example '+text.splitlines()[0], *text.splitlines()[1:]])
            doc[-1] += ' := by'
            doc.append(end)
        targets[len(changed)] = (name, old, new)

    for stem, content in (('Originals', intact), ('Variants', changed)):
        file = work/(stem+'.lean')
        text = '\n'.join(content+['end', 'end HardPetal', ''])
        file.write_text(text)
        (out/file.name).write_text(text)
        p = subprocess.run(['lean', '-j1', file.name], cwd=work, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if stem == 'Originals':
            assert p.returncode == 0, p.stdout
            print('All 13 original types accepted under the test transparency setting.')
            continue
        (out/'variants-errors.txt').write_text(p.stdout)
        reports = re.findall(r'^Variants\.lean:(\d+):\d+: (.+)$', p.stdout, re.M)
        assert p.returncode == 1 and len(reports) == len(CASES), reports
        assert sorted(int(row) for row, _ in reports) == sorted(targets), reports
        for row, message in reports:
            assert re.match(r'error: (Application t|T)ype mismatch', message), (row, message)
            name, before, after = targets[int(row)]
            print(f'{row}  {name}  type mismatch  {before} → {after}')
        print('Rejected', len(CASES), 'changed fields across all 13 numbered statements.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    check(*map(Path, sys.argv[1:]))
