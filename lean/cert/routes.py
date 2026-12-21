"""Trace references in elaborated proof terms to the mathematical components.

Only project declarations are included. Edges follow bodies, including types
of local terms within them. A reference need not be logically indispensable.
Full axiom collection and kernel replay are separate checks.
"""
from collections import Counter, defaultdict, deque
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent.parent
OUTSIDE = 'HardPetal.Petal.Fill.Outside.'
LAYERS = '_private.HardPetal.FigureEightLayers.0.HardPetal.FigureEight.Layers.id'
TESTS = {
    '1.1': ['HardPetal.Trail.obstruction'],
    '1.2': ['HardPetal.Torus.knot_type', 'HardPetal.Warp.CompactSphere.lemma32',
            'HardPetal.Space.doubling_values', 'HardPetal.Trail.plus', 'HardPetal.Trail.minus'],
    '1.3': ['HardPetal.Space.small', 'HardPetal.Angular.equations', 'HardPetal.Trail.omega'],
    '1.4': ['HardPetal.Trail.prescribed', 'HardPetal.Petal.realization', 'HardPetal.Board.step'],
    '1.5': ['HardPetal.Trail.arbitrary', 'HardPetal.Shield.theorem15'],
    '2.1': ['HardPetal.Exchange.full', 'HardPetal.Omega.lemma21_evenArc'],
    '2.2': ['HardPetal.Chords.return_iff'],
    '2.3': ['HardPetal.Chords.isolated_criterion'],
    '3.1': ['ReturnGrid.manuscriptLemma31', 'ReturnGrid.Arms.levels'],
    '3.2': ['HardPetal.Warp.manuscript32', 'HardPetal.Warp.CompactSphere.lemma32'],
    '4.1': ['HardPetal.MedJM.Columns.plus_candidates_iff',
            'HardPetal.MedJM.Columns.minus_candidates_iff'],
    '4.2': ['HardPetal.Block.lemma42'],
    '5.1': ['PetalProbability.Events.path51', 'PetalProbability.Dinner.exact_probability',
            'PetalProbability.Orbit.exit_expansion', 'PetalProbability.Chance.theorem51_C'],
}
SPECIAL = {
    OUTSIDE+'Drawing.unlabelled': [OUTSIDE+'Counts.zero', OUTSIDE+'Drawing.sector',
                                  'HardPetal.Petal.Fill.Star.Raw.unlabelled'],
    OUTSIDE+'spectrum': ['HardPetal.Space.unknot', OUTSIDE+'variation'],
    OUTSIDE+'prescribed': ['HardPetal.Trail.first_two', OUTSIDE+'realize'],
    OUTSIDE+'arbitrary': ['HardPetal.Trail.first_four', OUTSIDE+'realize'],
    'HardPetal.Space.three_required': ['HardPetal.FigureEight.f_requires_three',
                                       LAYERS+'₀', LAYERS+'₁', LAYERS+'₂'],
    'HardPetal.FigureEight.Layers.record_count': ['HardPetal.FigureEight.Layers.replay',
                                                  LAYERS+'₃', LAYERS+'₄'],
    'PetalProbability.Frequency.s4': ['PetalProbability.Frequency.caps',
                                      'PetalProbability.Frequency.totals'],
}


def graph(data, inventory):
    # Auxiliary equations can occur in several imports. Check multiplicity
    # against the independent module dump, then combine by constant name.
    declarations = Counter()
    theorems = set()
    for line in inventory.read_text().splitlines():
        kind, mod, name, *_ = line.split('\t')
        if kind not in {'MODULE', 'TOTAL'}:
            declarations[mod, name] += 1
        if kind == 'THEOREM':
            theorems.add(name)
    the_names = {k for _, k in declarations}
    edges, seen = defaultdict(set), Counter()
    for line in data.read_text().splitlines():
        mod, name, ty, body = line.split('\t')
        seen[mod, name] += 1
        edges[name].update(body.split())
        assert all(k in the_names for k in ty.split())
    assert seen == declarations and all(s <= the_names for s in edges.values())
    return edges, theorems


def trace(root, edges):
    prev, todo = {root: None}, deque([root])
    while todo:
        x = todo.popleft()
        for name in sorted(edges[x]):
            if name not in prev:
                prev[name] = x
                todo.append(name)
    return prev


def route(prev, end):
    path = []
    while end:
        path.append(end)
        end = prev[end]
    return ' -> '.join(reversed(path))


def check(out):
    edges, thms = graph(out/'References.tsv', out/'Dependencies.log')
    entries = [s.split('\t') for s in (HERE/'Claims.tsv').read_text().splitlines()[1:]]
    assert [row[0] for row in entries] == list(TESTS)
    assert len(entries) == 13
    rows = []
    print('Body references only. Each chain follows actual declared names.')
    for number, label, _, _, names in entries:
        root, *support = names.split()
        assert root in thms and set(support) <= thms
        prev = trace(root, edges)
        print('\n', number, label, root)
        for k in TESTS[number]:
            assert k in prev and k in thms, (number, k)
            print(route(prev, k))
        for k in support:
            status = 'direct' if k in edges[root] else 'transitive' if k in prev else 'companion'
            rows.append((number, root, status, k))
    for root, targets in SPECIAL.items():
        print('\n', root)
        assert root in thms
        prev = trace(root, edges)
        for k in targets:
            assert k in prev and k in thms, (root, k)
            print(route(prev, k))
    (out/'links.tsv').write_text('number\troot\trole\tstatement\n'+''.join(
        '\t'.join(row)+'\n' for row in rows))
    print('\nChecked', sum(map(len, TESTS.values()))+sum(map(len, SPECIAL.values())),
          'body-reference paths from', len(TESTS)+len(SPECIAL), 'roots.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    check(Path(sys.argv[1]))
