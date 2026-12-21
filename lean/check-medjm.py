"""Build from source and report exact theorem statements and dependencies.

Use Python 3.10 or later. Run from any directory. No TeX, archive,
network download, or prebuilt project object is required.
"""
from argparse import ArgumentParser
from collections import Counter
from contextlib import nullcontext
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
import json
import os
import shlex
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SUPPORT = ROOT / 'overnight_artifacts/lifecycle/research'
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
VERSION = '4.36.0'
LEAN_COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
BANNED = re.compile(r'\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler)\b')
BAD_LOG = re.compile(r'(?i)(?:warning:|error:|sorryAx|ofReduceBool|trustCompiler|native_decide|_native\.)')


def require(ok, message):
    if not ok:
        raise RuntimeError(str(message))


def inventory(core):
    kernel = {'.'.join(p.relative_to(HERE).with_suffix('').parts): p
              for p in [HERE/'HardPetal.lean', *sorted((HERE/'HardPetal').rglob('*.lean'))]}
    flats = {}
    if not core:
        for d in (HERE/'HardPetalProofs', HERE/'MedJM', SUPPORT/'fixedcut', SUPPORT/'finite'):
            for p in sorted(d.rglob('*.lean')):
                require(p.stem not in flats and p.stem not in kernel, p)
                flats[p.stem] = p
    files = kernel | flats
    expect = (HERE/'Referee.modules').read_text().splitlines()
    if core:
        expect = [m for m in expect if m == 'HardPetal' or m.startswith('HardPetal.')]
    require(sorted(files) == expect, ('module mismatch', set(files) ^ set(expect)))
    for m, p in files.items():
        require(p.is_file() and not p.is_symlink(), p)
        text = p.read_text()
        require(not BANNED.search(text), ('forbidden declaration or proof shortcut', m))
    return kernel, flats


def input_list(files, history, article):
    extra = [HERE/n for n in ['lakefile.lean', 'lake-manifest.json', 'lean-toolchain',
                              'cert/build.cpp', 'cert/route.hpp', 'cert/nine.py', 'Referee.txt',
                              'Referee.lean.in', 'Referee.modules', 'check-medjm.py']]
    if 'TrailTargets' in files:
        extra.append(HERE/'Guide.lean.in')
    if 'FrequencyStatement' in files:
        extra.append(HERE/'cert/frequency.cpp')
    if article:
        extra += [HERE/'cert/article.py', HERE/'cert/article_controls.py',
                  HERE/'cert/claims.py', HERE/'cert/countercheck.py', HERE/'cert/numbered.py',
                  HERE/'Claims.tsv', HERE/'Reach.lean.in', HERE/'cert/routes.py'] + [
            ROOT/'paper'/d/f for d in ('', 'zh') for f in ('main.tex','supplement.tex')]
    if history:
        extra += [HERE/'HardPetalProofs'/n for n in ['units.txt','verify.sh']]
        extra += [SUPPORT.parent/n for n in [
            'checks/lean_audit.py', 'checks/extra_proofs.py', 'checks/base-declarations.tsv',
            'checks/shield-axioms.log.xz', 'checks/extra-declarations.tsv',
            'checks/extra_contracts.lean.in', 'logs/base-decls/native.tsv',
            'logs/gate3/decls/native.tsv', 'logs/gate3/decls/axioms.log',
            'logs/gate3/decls/declarations.tsv']]
    sources = sorted([*files.values(), *extra])
    require(len(sources) == len(set(sources)), 'duplicate files')
    for p in sources:
        require(p.is_file() and p.resolve() == p, ('missing or linked file', p))
    return sources


def hashes(paths):
    return ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n' for p in paths)


def get(args, cwd, env):
    return subprocess.check_output(args, cwd=cwd, text=True, env=env).strip()


def math_imports(files):
    return sorted({name for src in files.values()
                   for name in re.findall(r'^import[ \t]+(Mathlib(?:\.\w+)*)\b',
                                          src.read_text(), re.M)})


def checkout(directory, commit, env):
    rev = get(['git', 'rev-parse', 'HEAD'], directory, env)
    require(rev == commit, ('unexpected HEAD', directory, rev, commit))
    status = get(['git', 'status', '--porcelain', '-uno'], directory, env)
    require(not status, ('tracked dependency sources modified', directory, status))
    return rev


def dependencies(root, files, prefix, env, out):
    """Record the pinned Lean search path and reject stale project objects."""
    rev = checkout(root, MATHLIB, env)
    require((root/'lean-toolchain').read_text().strip() == (HERE/'lean-toolchain').read_text().strip(),
            'mathlib and project toolchains differ')
    env['MATHLIB4_DIR'] = str(root)
    imports = math_imports(files)
    missing = [m for m in imports if not (
        root/'.lake/build/lib/lean'/Path(*m.split('.'))).with_suffix('.olean').is_file()]
    require(not missing, ('missing Mathlib cache, see --imports', missing))
    leanpath = get(['lake', 'env', 'printenv', 'LEAN_PATH'], root, env)
    paths = [Path(p) if Path(p).is_absolute() else root/p for p in leanpath.split(os.pathsep)]
    manifest = json.loads((root/'lake-manifest.json').read_text())
    revisions = ['lean\t'+LEAN_COMMIT, 'mathlib\t'+rev]
    expected = [root/'.lake/build/lib/lean', prefix/'lib/lean']
    for dep in manifest['packages']:
        require(dep['type'] == 'git', dep['name'])
        folder = root/manifest['packagesDir']/dep['name']
        revision = checkout(folder, dep['rev'], env)
        revisions.append(dep['name']+'\t'+revision)
        expected.append(folder/'.lake/build/lib/lean')
    require({p.resolve() for p in paths} == {p.resolve() for p in expected},
            ('unexpected search path', leanpath))
    names = set(files) | {'MedJMComplete'}
    for p in paths:
        if not p.is_dir():
            continue
        # Project modules are either flat or in the HardPetal namespace.
        require(not (p/'HardPetal').exists(), ('shadowed namespace', p))
        require(not (names & {q.stem for q in p.glob('*.olean')}), ('shadowed module', p))
    (out/'versions.tsv').write_text('\n'.join(revisions)+'\n')
    (out/'imports.txt').write_text('\n'.join(imports)+'\n')
    print('Mathlib', rev, 'and', len(manifest['packages']), 'pinned packages', flush=True)
    return os.pathsep.join(map(str, paths))


def run(cmd, cwd, env, log):
    start = time.monotonic()
    with log.open('w') as out:
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
    data = log.read_text()
    if proc.returncode or BAD_LOG.search(data):
        hits = [s[:200] for s in data.splitlines() if BAD_LOG.search(s)]
        raise RuntimeError(f'{cmd} in {cwd} returned {proc.returncode}, see {log}\n'
                           + '\n'.join(hits[:10]) + '\n' + data[-1200:])
    return time.monotonic() - start


def build_units(units, jobs, scratch, env, logs):
    """Single-threaded Lean processes, ordered by the import graph."""
    pending = {m: set(re.findall(r'^import\s+(\S+)', p.read_text(), re.M)) & units.keys()
               for m, p in units.items()}
    # These proofs reduce columns of up to 2,033,978 bits at once.
    # Run at most one large table reduction per build, even with --jobs.
    large = {'Frequency'+suffix for suffix in
             ('Small', 'Caps', 'Order', 'PageA', 'PageB', 'PageC', 'PageD')}
    done, running = set(), {}

    def task(m):
        obj = scratch/(m+'.olean')
        src = units[m]
        t = run(['lean', '-j1', '-o', str(obj), src.name], src.parent,
                env, logs/(m+'.log'))
        require(obj.is_file() and obj.stat().st_size > 0, obj)
        return t

    with ThreadPoolExecutor(jobs) as pool:
        while pending or running:
            for m in sorted(pending):
                if len(running) == jobs:
                    break
                if m in large and not large.isdisjoint(running.values()):
                    continue
                if pending[m] <= done:
                    running[pool.submit(task, m)] = m
                    del pending[m]
            require(running, ('cyclic imports', sorted(pending)))
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                elapsed = f.result()
                m = running.pop(f)
                done.add(m)
                print(f'[{len(done)}/{len(units)}] {m} {elapsed:.1f}s', flush=True)
    require(done == set(units), 'incomplete build')


def inspect(files, core, fresh, scratch, env, out):
    # An import-only root ensures that the auditing metaprogram is
    # not a hypothesis or an import of the mathematical development.
    names = sorted(files)
    root = ''.join('import '+m+'\n' for m in names)
    source = scratch/'MedJMComplete.lean'
    source.write_text(root)
    (out/source.name).write_text(root)
    run(['lean', '-j1', '-o', 'MedJMComplete.olean', source.name],
        scratch, env, out/'root.log')
    keys = (HERE/'Referee.txt').read_text()
    if core:
        keys = keys.split('# Article')[0]
    keys = [k for k in keys.splitlines() if k and not k.startswith('#')]
    require(keys and len(keys) == len(set(keys)), 'empty or duplicate theorem list')
    statements = 'import MedJMComplete\n' + ''.join(
        f'#check {k}\n#print axioms {k}\n' for k in keys)
    report = 'import Lean\nimport MedJMComplete\n' + (HERE/'Referee.lean.in').read_text().replace(
        '@@MODULES@@', ', '.join(chr(96)+m for m in names))
    queries = [('Statements', statements), ('Dependencies', report)]
    if not core:
        guide = (HERE/'Guide.lean.in').read_text()
        require(guide.startswith('import MedJMComplete\n') and not BANNED.search(guide),
                'bad guide or proof shortcut')
        queries.append(('Guide', guide))
    for stem, code in queries:
        (scratch/(stem+'.lean')).write_text(code)
        (out/(stem+'.lean')).write_text(code)
        run(['lean','-j1',stem+'.lean'], scratch, env, out/(stem+'.log'))

    modules, rows, entries, thms, decls = {}, Counter(), Counter(), set(), set()
    allowed = {'propext', 'Quot.sound', 'Classical.choice'}
    kinds = {'THEOREM', 'DEFINITION', 'OPAQUE', 'INDUCTIVE', 'CONSTRUCTOR',
             'RECURSOR', 'QUOTIENT'}
    lines = (out/'Dependencies.log').read_text().splitlines()
    for line in lines[:-1]:
        kind, m, *rest = line.split('\t')
        if kind == 'MODULE':
            require(m not in modules and len(rest) == 2, line)
            modules[m] = tuple(map(int, rest))
        else:
            require(kind in kinds and len(rest) == 2, line)
            name, deps = rest
            require(deps.startswith('#[') and deps.endswith(']') and
                    (not deps[2:-1] or set(deps[2:-1].split(', ')) <= allowed), line)
            entries[m] += 1
            decls.add(name)
            if kind == 'THEOREM':
                rows[m] += 1
                thms.add(name)
    total, count = sum(rows.values()), sum(entries.values())
    require(sorted(modules) == names and set(entries) <= set(modules)
            and all((rows[m],entries[m]) == n for m,n in modules.items()), 'module coverage')
    require(lines[-1] == f'TOTAL\t{len(files)}\t{total}\t{count}', 'inconsistent total')
    require(set(keys) <= thms, ('missing theorem', set(keys)-thms))
    require(source.read_text() == root, 'changed replay root')
    print(f'Checked {len(names)} modules, {count} entries ({len(decls)} distinct names), '
          f'including {total} theorem entries ({len(thms)} names) with auxiliaries.')
    print('Project axioms 0. Dependencies within propext, Quot.sound, Classical.choice.')
    print(f'{len(keys)} statements and axiom lists in {out}/Statements.log', flush=True)
    if not core:
        print(f'Article definitions and statement checks in {out}/Guide.log', flush=True)
    if fresh:
        t = run(['leanchecker', '--fresh', '--verbose', 'MedJMComplete'],
                scratch, env, out/'fresh.log')
        require((out/'fresh.log').read_text().count('replaying MedJMComplete with --fresh') == 1,
                'missing fresh replay')
        print(f'Fresh kernel replay succeeded in {t:.1f}s.', flush=True)
    return (f'{count} declaration entries ({len(decls)} names), '
            f'{total} theorem entries ({len(thms)} names)')


def references(files, work, word, env, out):
    """Keep actual body references distinct from the curated reading list."""
    modules = ', '.join(chr(96)+name for name in sorted(files))
    text = 'import Lean\nimport MedJMComplete\n' + (
        word/'Reach.lean.in').read_text().replace('@@MODULES@@', modules)
    (work/'References.lean').write_text(text)
    (out/'References.lean').write_text(text)
    run(['lean', '-j1', 'References.lean'], work, env, out/'References.tsv')
    run([sys.executable, '-I', 'cert/routes.py', str(out)], word, env, out/'routes.log')
    print((out/'routes.log').read_text().splitlines()[-1], flush=True)


def compare(stage, work, env, out):
    """Reuse the checked objects. The two pinned historical inventories
    retain their independent declaration, body and multiplicity checks."""
    code = """
from pathlib import Path
from runpy import run_path
import os, sys
work,out = map(Path,sys.argv[1:])
checks = Path('overnight_artifacts/lifecycle/checks').resolve()
legacy = run_path(str(checks/'lean_audit.py'))
extra = run_path(str(checks/'extra_proofs.py'))
extra['anchors']()
extra['sources']()
for d in ('legacy','additional'):
    (out/d).mkdir()
legacy['record'](work,out/'legacy',legacy['sources'](False),False)
extra['record'](work,os.environ.copy(),out/'additional')
"""
    with (out/'history.log').open('w') as log:
        # This output also records the OLD dependencies, before their removal.
        subprocess.run([sys.executable, '-I', '-c', code, str(work), str(out)],
                       cwd=stage, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
    require((out/'legacy/native.tsv').stat().st_size == 0, 'nonempty compiler dependency list')
    shutil.copyfile(stage/'overnight_artifacts/lifecycle/checks/extra_contracts.lean.in',
                    work/'Contracts.lean')
    run(['lean','-j1','Contracts.lean'], work, env, out/'contracts.log')
    print('Historical signatures and supplementary contracts checked.', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mathlib', nargs='?', type=Path, help='built mathlib4 checkout')
    parser.add_argument('--core', action='store_true', help='only the standalone word library')
    parser.add_argument('--article', action='store_true',
                        help='match EN/ZH paths and tables with the checked Lean inputs')
    parser.add_argument('--history', action='store_true',
                        help='compare declarations with both archived inventories')
    parser.add_argument('--fresh', action='store_true', help='replay from an empty environment')
    parser.add_argument('--out', type=Path, help='new directory for logs')
    parser.add_argument('--jobs', type=int, default=3, help='concurrent extension files')
    parser.add_argument('--imports', action='store_true',
                        help='print Mathlib imports for lake exe cache get, then exit')
    parser.add_argument('--keep', action='store_true',
                        help='keep the isolated objects for follow-up Lean queries')
    args = parser.parse_args()
    if args.imports:
        if len(sys.argv) != 2:
            parser.error('use --imports by itself')
        a, b = inventory(False)
        print(*math_imports(a | b), sep='\n')
        return
    if args.core and args.article:
        parser.error('--article needs the extension proofs')
    if args.core and args.history:
        parser.error('--history also needs the Mathlib extension proofs')
    if not args.core and args.mathlib is None:
        parser.error('supply a built Mathlib checkout or select --core')
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    start = time.monotonic()
    env = dict(os.environ, CUDA_VISIBLE_DEVICES='', LEAN_NUM_THREADS='1', OMP_NUM_THREADS='1')
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'PETAL_HINTS', 'LEAN_SYSROOT'):
        env.pop(key, None)
    prefix = Path(get(['lean','--print-prefix'], HERE, env))
    env['PATH'] = str(prefix/'bin') + os.pathsep + env['PATH']
    version = get(['lean','--version'], HERE, env)
    require('version '+VERSION+',' in version, version)
    require(get(['lean', '--githash'], HERE, env) == LEAN_COMMIT, 'unexpected Lean revision')
    kernel, units = inventory(args.core)
    files = kernel | units
    sources = input_list(files, args.history, args.article)
    checksums = hashes(sources)
    manifest = ROOT/'review-inputs.sha256'
    if manifest.exists():
        # The optional source bundle carries its own file list. A subset
        # run still verifies every file it is about to use.
        expected = manifest.read_text()
        require(set(checksums.splitlines()) <= set(expected.splitlines()), 'bundle hash mismatch')
        if args.history and args.article:
            require(checksums == expected, 'bundle file list mismatch')
        print('Matched bundle input digests.', flush=True)
    if args.out:
        out = args.out.resolve()
        out.mkdir(parents=True, exist_ok=False)
    else:
        out = Path(tempfile.mkdtemp(prefix='medjm-report-')).resolve()
    logs = out/'build'
    logs.mkdir()
    print(version, 'Logs', out, flush=True)
    (out/'sources.sha256').write_text(checksums)
    math = []
    if not args.core:
        mathroot = args.mathlib.resolve(strict=True)
        env['MATHLIB4_DIR'] = str(mathroot)
        math = [dependencies(mathroot, files, prefix, env, out)]
    stage_dir = nullcontext(out/'checked') if args.keep else tempfile.TemporaryDirectory(
        prefix='medjm-check-')
    with stage_dir as path:
        stage = Path(path).resolve()
        for p in sources:
            q = stage/p.relative_to(ROOT)
            q.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(p, q)
        copied = ''.join(f'{sha256((stage/p.relative_to(ROOT)).read_bytes()).hexdigest()}'
                         f'  {p.relative_to(ROOT)}\n' for p in sources)
        require(copied == checksums, 'staged sources differ')
        word = stage/'lean'
        work = stage/'objects'
        work.mkdir()
        if args.article:
            run([sys.executable,'-I','cert/claims.py'], word, env, out/'claims.log')
            print('Matched 13 numbered results in both languages. See claims.log.', flush=True)
            run([sys.executable,'-I','cert/article.py'], word, env, out/'article.log')
            run([sys.executable,'-I','cert/article_controls.py'], word, env, out/'mutations.log')
            print((out/'article.log').read_text().strip(), flush=True)
        run([sys.executable,'-I','cert/nine.py'], word, env, out/'nine.log')
        t = run(['lake','build','HardPetal','HardPetal.Lanes.Nine','HardPetal.Lanes.Controls'],
                word, dict(env, LEAN_NUM_THREADS=str(min(args.jobs, 2))), out/'lake.log')
        lib = word/'.lake/build/lib/lean'
        for m in kernel:
            require((lib/Path(*m.split('.'))).with_suffix('.olean').is_file(), m)
        print(f'Standalone library built in {t:.1f}s.', flush=True)
        env['LEAN_PATH'] = os.pathsep.join([str(work), str(lib), *math])
        run(['lean','-j1','HardPetal/Main.lean'], word, env, out/'main.log')
        if not args.core:
            # Only data are generated. The proof of coverage is independent
            # of the generator and of its reported row counts.
            hints = work/'tables'
            hints.mkdir()
            gen = work/'survey'
            run([env.get('CXX','c++'), '-std=c++17', '-O3', 'cert/frequency.cpp',
                 '-o', str(gen)], word, env, out/'survey-build.log')
            run([str(gen), str(hints)], word, env, out/'survey.log')
            require(len(list(hints.glob('freq*.bin'))) == 30, 'incomplete event tables')
            env['PETAL_HINTS'] = str(hints)
        build_units({m:stage/p.relative_to(ROOT) for m,p in units.items()}, args.jobs,
                    work, env, logs)
        if args.history:
            compare(stage, work, env, out)
        total = inspect(files, args.core, args.fresh, work, env, out)
        if args.article:
            references(files, work, word, env, out)
            run([sys.executable, '-I', 'cert/countercheck.py', str(work), str(out)],
                word, env, out/'countercheck.log')
            run([sys.executable, '-I', 'cert/numbered.py', str(work), str(out)],
                word, env, out/'numbered.log')
            print('Positive controls passed. Type rejections in countercheck.log and numbered.log.',
                  flush=True)
        a, b = inventory(args.core)
        require(checksums == hashes(input_list(a | b, args.history, args.article)), 'input changed')
        if args.keep:
            # Local paths only. No precompiled objects are distributed.
            (out/'environment.sh').write_text(
                'export PATH='+shlex.quote(str(prefix/'bin'))+':"$PATH"\n'
                'export LEAN_PATH='+shlex.quote(env['LEAN_PATH'])+'\n'
                'export LEAN_NUM_THREADS=1\n')
            print('Checked objects retained. Source', out/'environment.sh', flush=True)
    result = (f'{len(files)} modules, {total}, {time.monotonic()-start:.1f}s, '
              f'fresh replay {args.fresh}, historical comparison {args.history}, article {args.article}\n')
    (out/'success.txt').write_text(result)
    print('OK', result, flush=True)


if __name__ == '__main__':
    main()
