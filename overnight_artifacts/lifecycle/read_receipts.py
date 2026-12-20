"""Recount the printed Lean dependencies and layer digests from two runs.

No project code is imported. For an actual build, use the gate or the
fresh archive's check.sh. Only the machine-readable THM rows are counted.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter, defaultdict
import sys

if not __debug__:
    raise SystemExit("Assertions required.")

here = Path(__file__).resolve().parent
standard = {'propext', 'Classical.choice', 'Quot.sound'}
suffix = 'HardPetal.FigureEight.Layers.'
native = {prefix + suffix + name + '._native.native_decide.ax_1_1': n
          for prefix, name, n in [('_private.HardPetal.FigureEightLayers.0.', 'verified', 17),
                                  ('', 'third_checked', 7), ('', 'fourth_checked', 4)]}
projections = {'decls': 'f97fa5e609a5ca14c1861ec2a1a2e9b26e200f537ab4fc111b4ee53a5f77d858',
               'extras': '3825be7eb57ae7f5aeb2798816234d938e44c858cb470eaa23554cf4bc88fecf'}
# SHA-256 of the byte-sorted module + TAB + THM lines, including final LF.
# Independent derivation on each axioms.log:
# awk '/^MODULE / {m=substr($0,8)} /^THM / {print m "\t" $0}' | LC_ALL=C sort | sha256sum
identities = {'decls': '60e4ce50d7b428a9e9f9b0da7fcda8a990774c8e510e6315cefa86e1e00c98df',
              'extras': '4b55491e5ad7d9b248f173b893250a7e0252b8d70fb1433bd50809158acdd9b2'}
members = '33ee8af4b64f97fa71acdc1e6885bc3ad310d3c28dc270de6c8b9de5dc63d0e8'

layers = [
    'layer 0 9 5b8ffc8a2810be1f19bad7cdf527fc8c8aeed3cfda05d30dde105ccc2f8b6521',
    'layer 1 1593 37c5698a1d52531bf9b04edfaacbb4f24cf1bad80a648846bbe8e368629857b7',
    'layer 2 242423 295c24a859783cf628c5d9d8c12a04b19fc416088239632717b2613f4fed1f47',
    'layer 3 255082 e0bc6b1872deac54457927012a055fd00ed1dd267652b08bd4223980b76563fb',
    'layer 4 435384 a72b76d164bf6e3a8ae97d9959d89585e21188f397ba9632f94334475c0ffbb0',
]
extra_checks = [
    '[REJECTED] theorem14_fixed added premise. Contract and declaration checks.',
    '[REJECTED] theorem51_finite added premise. Contract and declaration checks.',
    '[REJECTED] exchanges Lean elaboration.',
    '[REJECTED] loss Lean elaboration.',
    '[REJECTED] boundary Lean elaboration.',
    '[REJECTED] interval Lean elaboration.',
    '[REJECTED] drop import manifest.',
    '[REJECTED] substitute import manifest.',
    '[REJECTED] duplicate import manifest.',
    '[REJECTED] order import manifest.',
    '[OK] Contract calls before and after 2 premise, 4 proof and 4 import controls.',
    '[OK] All 140+29 proof imports and additional declarations checked.',
]


def frames(root):
    # The separate zip entry point includes the core replay in core.log.
    key = 'checker.log' if (root / 'checker.log').is_file() else 'core.log'
    files = [key, 'combined-checker.log', 'extras/fresh.log']
    if key == 'checker.log':
        assert not any(s.startswith('replaying ') for s in (root / 'core.log').read_text().splitlines())
    for path, target in zip(files, ['HardPetal', 'KnotAudit', 'CompletePetalAudit'], strict=True):
        marked = [s for s in (root / path).read_text().splitlines() if s.startswith('replaying ')]
        assert marked == ['replaying ' + target + ' with --fresh'], (target, marked)
    print('Three fresh markers in', *files)


def read_one(root):
    types = Counter()
    uses = Counter()
    pair_rows = []
    all_keys, modules = set(), []
    by_name = defaultdict(dict)
    declarations_by_name = defaultdict(dict)
    for part, n, size, declarations in [('decls', 140, 13988, 4140), ('extras', 29, 546, 316)]:
        folder = root / part
        sig = (folder/'declarations.tsv').read_bytes()
        assert sha256(sig).hexdigest() == projections[part], part
        records = sig.decode().splitlines()
        assert len(records) == declarations
        for line in records:
            kind, name, fingerprint, unit = line.split('\t')
            assert unit not in declarations_by_name[name], (name, unit)
            declarations_by_name[name][unit] = (kind, fingerprint)
            types[kind] += 1
        data = (folder/'axioms.log').read_text()
        assert all(token not in data for token in ['sorryAx', 'ofReduceBool', 'trustCompiler'])
        ax = [s[6:] for s in data.splitlines() if s.startswith('AXIOM ')]
        assert Counter(ax) == Counter(list(native) if part == "decls" else [])
        group = [s[7:] for s in data.splitlines() if s.startswith('MODULE ')]
        assert len(group) == n
        modules.extend(group)
        rows = [s for s in data.splitlines() if s.startswith('THM ')]
        assert len(rows) == size
        canonical = []
        unit = None
        for row in data.splitlines():
            if row.startswith('MODULE '):
                unit = row[7:]
            if not row.startswith('THM '):
                continue
            name, body = row[4:].split(' #[', 1)
            key = (unit, name)
            assert unit in group and body.endswith(']') and key not in all_keys, key
            all_keys.add(key)
            canonical.append((unit + '\t' + row + '\n').encode())
            dependencies = body[:-1].split(', ') if body[:-1] else []
            assert len(set(dependencies)) == len(dependencies)
            assert set(dependencies) <= (standard | set(ax)), (name, dependencies)
            by_name[name][unit] = tuple(dependencies)
            uses.update(dependencies)
            pair_rows.extend((a, name) for a in dependencies if a in native)
        signature = sha256(b''.join(sorted(canonical))).hexdigest()
        assert signature == identities[part], ('theorem identity or dependency row differs', part)
        print('Canonical', part, len(canonical), signature)
    assert len(set(modules)) == len(modules) == 169 and len(all_keys) == 14534
    repeated = {name: set(group) for name, group in by_name.items() if len(group) > 1}
    assert repeated == {
        'HardPetal.FigureEight.fromZero.eq_1': {'HardPetal.FigureEightCounts','HardPetal.InsertionCounts'},
        'HardPetal.Omega.Paired.eq_1': {'HardPetal.OmegaPairing','HardPetalReferee'},
        'HardPetal.Omega.raised.eq_1': {'BlockEight','BlockPeel'},
        'HardPetal.Omega.reductionWord.eq_1': {'HardPetal.OmegaReductionPrefix','HardPetal.OmegaReductionShape'},
        'HardPetal.Omega.spin.eq_1': {'HardPetal.OmegaOrbit','HardPetal.OmegaPairing','HardPetalReferee'},
        'HardPetal.gShift.eq_1': {'HardPetal.InsertionPeak','HardPetal.OmegaReductionPrefix',
                                'FourMoves','HardPetalReferee'},
        'HardPetal.isValidXMW.eq_1': {'HardPetal.FigureEight','HardPetalReferee','Proofs'},
        'HardPetal.swapMW.eq_1': {'HardPetal.OmegaReductionPrefix','DescentPath'},
        'PetalProjection.planar.eq_1': {'PolygonalChord','RealCrossings'},
    }
    assert repeated == {name: set(d) for name, d in declarations_by_name.items() if len(d) > 1}
    assert len(by_name) == 14521 and len(declarations_by_name) == 4443
    assert all(len(set(d.values())) == 1 for d in declarations_by_name.values())
    assert all(len(set(d.values())) == 1 for d in by_name.values())
    distinct = Counter(a for d in by_name.values() for a in next(iter(d.values())))
    assert distinct == dict(native, propext=13860, **{'Classical.choice':4441,'Quot.sound':12567}), distinct
    for name,group in sorted(repeated.items()):
        formula, = set(declarations_by_name[name].values())
        deps, = set(by_name[name].values())
        assert formula[0] == 'TYPE' and not set(deps) & set(native)
        assert (set(deps) == standard if name == 'PetalProjection.planar.eq_1' else not deps)
        print('Repeated', name, *sorted(group), formula[1], deps)
    imports = (root/'extras/CompletePetalAudit.lean').read_text().splitlines()
    assert imports == ['import Lean'] + ['import ' + m for m in modules]
    assert 'replaying CompletePetalAudit with --fresh' in (root/'extras/fresh.log').read_text().splitlines()
    frames(root)
    assert types == {'TYPE':2102,'BODY':1405,'PRIVATE':660,'CTOR':229,'IND':60}, types
    assert uses == dict(native, propext=13861, **{'Classical.choice':4442,'Quot.sound':12568}), uses
    affected = {t for _, t in pair_rows}
    assert len(affected) == 21 and len(pair_rows) == 28
    assert set(modules) - {m for m, _ in all_keys} == {'HardPetal', 'HardPetal.Main'}
    pairs = (root/'decls/native.tsv').read_text().splitlines()
    assert sorted(a+'\t'+t for a, t in pair_rows) == pairs
    assert sha256((root/'decls/native.tsv').read_bytes()).hexdigest() == (
        '79d0364880f0f38b7a355dc52293cc94085dbb4460d441bce367bae75923d08d')
    lay = (root/'layers.log').read_text().splitlines()
    assert lay.count('[OK] 934491 records, five layers, three exact sorted sequences agree.') == 1
    assert lay.count('Six rejection controls including a valid equal-count substitution passed') == 1
    for label in ['cpp', 'python', 'lean']:
        assert [s for s in lay if s.startswith(label+' ')] == [f'{label} 934491 {members}'], label
    sizes = [9,1593,242423,255082,435384]
    assert [(int(s[1]), int(s[2])) for s in map(str.split, lay) if s and s[0]=='layer'] == list(enumerate(sizes))
    assert [s for s in lay if s.startswith('layer ')] == layers, 'layer digests'
    controls = (root/'extra-proofs.log').read_text().splitlines()
    assert sum(row.startswith('[REJECTED]') for row in controls) == 10
    assert '[OK] All 140+29 proof imports and additional declarations checked.' in controls
    assert [s for s in controls if s.startswith(('[REJECTED]', '[OK]'))] == extra_checks, 'control names'
    empty = sum(not deps for g in by_name.values() for deps in g.values())
    empty_names = sum(not next(iter(g.values())) for g in by_name.values())
    assert (empty, empty_names) == (667, 655)
    print('THM in 167 modules. No recorded axioms by row, by name', empty, empty_names)
    print('Three exact global digests, five layer digests and twelve control lines checked.')
    print(root.name, 'modules', len(modules), 'THM by module', len(all_keys), 'distinct printed names', len(by_name), 'projections', sum(types.values()), dict(types))
    print('standard', {k: uses[k] for k in sorted(standard)}, 'native uses', len(pairs), 'distinct affected', len(affected))
    print('projections by name', len(declarations_by_name), 'standard by name', {k: distinct[k] for k in sorted(standard)})
    print('five layers', sizes, sum(sizes), members)
    for a in native:
        print(a, uses[a])
    return modules, all_keys, by_name, declarations_by_name, types, uses, sorted(pair_rows)


if __name__ == '__main__':
    args = sys.argv[1:]
    roots = [Path(p) for p in args] if args else [here/'logs'/d for d in ('gate3','referee')]
    assert len({p.resolve(strict=True) for p in roots}) == len(roots), 'repeated directory'
    first = read_one(roots[0])
    for path in roots[1:]:
        assert first == read_one(path)
    print('[OK] Counts checked for', len(roots), 'run(s).')
