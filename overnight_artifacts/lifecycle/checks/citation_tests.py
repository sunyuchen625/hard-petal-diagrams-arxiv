"""Inject locator and version errors only into temporary copies of the TeX files."""
import os
from pathlib import Path
from subprocess import run, check_output
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit('Assertions required')
checks = Path(__file__).resolve().parent
gitdir = check_output(['git', 'rev-parse', '--absolute-git-dir'], text=True).strip()
env = dict(os.environ, GIT_DIR=gitdir)
main = ('paper/main.tex', 'paper/zh/main.tex')
sup = ('paper/supplement.tex', 'paper/zh/supplement.tex')
bib = ('paper/references.bib',)
paths = {Path(p).with_suffix(ext) for p in main + sup for ext in ('.tex', '.aux', '.bbl')}
paths.add(Path(bib[0]))
paths.update(Path('submission') / name for name in (
    'SUBMISSION_PACKAGE.md', 'arxiv-metadata.txt', 'initial-cover-letter.tex',
    'title-page-and-declarations.tex', 'declarations-snippet.tex'))
original = {p:p.read_bytes() for p in paths}
cases = [
    (main, 'Theorem~11.11]', 'Theorem~11.12]', 'citation locators'),
    (main[1:], 'Theorem~4.15]', 'Theorem~4.14]', 'citation locators'),
    (sup, 'Proposition~1]', 'Proposition~2]', 'citation locators'),
    (bib, 'abs/2605.25322v7', 'abs/2605.25322v6', 'Ozawa version'),
    (bib, '2605.25322v7}}', '2605.25322v6}}', 'Ozawa version'),
    (bib, 'arXiv:2310.09569', 'arXiv:2310.09596', 'Nie link'),
]

with TemporaryDirectory(prefix='petal-cites-') as tmp:
    root = Path(tmp)
    for p, data in original.items():
        (root/p).parent.mkdir(parents=True, exist_ok=True)
        (root/p).write_bytes(data)

    def check(name, failure=None):
        result = run([sys.executable, '-I', str(checks/(name+'.py'))], cwd=root,
                     capture_output=True, text=True, env=env)
        if failure is None:
            assert result.returncode == 0 and '[OK]' in result.stdout, result.stderr
        else:
            assert result.returncode == 1 and 'AssertionError' in result.stderr, result.stderr
            assert failure in result.stderr.splitlines()[-1], result.stderr

    for name in ['alignment', 'registry']:
        check(name)
    for files, before, after, failure in cases:
        name = 'registry' if files == bib else 'alignment'
        for f in files:
            data = original[Path(f)]
            assert data.count(before.encode()) == 1, (before, f)
            (root/f).write_bytes(data.replace(before.encode(), after.encode()))
        check(name, failure)
        print('REJECT', ', '.join(files), before, '->', after, failure)
        for f in files:
            (root/f).write_bytes(original[Path(f)])
        check(name)

assert len(cases) == len(set(cases)) == 6
assert all(p.read_bytes() == b for p,b in original.items())
print('[OK] 6 citation rejection tests with restored controls.')
