"""Locate the reviewed English and Chinese theorem blocks and the Lean statements.

This is a change detector for manually paired text, not a translation engine.
For each of the 13 numbered results, the verifier separately checks that every
associated name is an actual theorem in the fresh project environment.
"""

from hashlib import sha256
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent.parent
LABEL = re.compile(r'\\begin\{(lemma|theorem)\}\s*\\label\{([^}]+)\}.*?\\end\{\1\}', re.S)


def blocks(t):
    items = []
    for m in LABEL.finditer(t):
        kind, label = m.group(1, 2)
        assert label.startswith('lem:' if kind == 'lemma' else 'thm:'), label
        first = 1 + t.count('\n', 0, m.start())
        last = first + m[0].count('\n')
        items.append((label, first, last, sha256(m[0].encode()).hexdigest()))
    for pat in ('begin', 'end'):
        assert len(items) == len(re.findall(r'\\' + pat + r'\{(?:lemma|theorem)\}', t))
    return items


def matches(rows, table, lang):
    assert len(table) == len(rows)
    for row, item in zip(rows, table, strict=True):
        n, label, en, zh, _ = row
        if label != item[0] or item[3] != (en if lang == 'EN' else zh):
            raise ValueError((lang, n, label, 'compare statement and declarations again'))


def check():
    keys = set((HERE/'Referee.txt').read_text().splitlines())
    rows = [s.split('\t') for s in (HERE/'Claims.tsv').read_text().splitlines()[1:]]
    assert len(rows) == len({row[1] for row in rows}) == 13
    for lang, part in [('EN', ''), ('ZH', 'zh')]:
        file = HERE.parent/'paper'/part/'main.tex'
        t = file.read_text()
        table = blocks(t)
        matches(rows, table, lang)
        for row, item in zip(rows, table, strict=True):
            n, label, _, _, names = row
            msg = (file, n, label, 'compare statement and declarations again')
            assert names and set(names.split()) <= keys, msg
            prefix = 'theorem' if label.startswith('thm:') else 'lemma'
            target = 'HardPetal.Article.' + prefix + n.replace('.', '')
            assert names.split()[0] == target and len(names.split()) > 1, msg
            print(lang, n, label, f'{file.relative_to(HERE.parent)}:{item[1]}-{item[2]}', names)
        # Corrupt each paired statement in isolation without changing its labels.
        for index, m in enumerate(LABEL.finditer(t)):
            other = t[:m.end(2)+1] + ' altered ' + t[m.end(2)+1:]
            try:
                matches(rows, blocks(other), lang)
            except ValueError as error:
                assert error.args[0][:3] == (lang, rows[index][0], rows[index][1])
            else:
                raise AssertionError((file, index, 'undetected change'))
    print('13 numbered statements in both languages match the reviewed text.')
    print('26 single-statement alterations detected.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    check()
