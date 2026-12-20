"""Audit the additional 29 modules separately from the original 140.

Use this from the full gate or reviewer/check.sh. Both keep the scratch
from HardPetalProofs/verify.sh and build the required KnotAudit.olean.
The second argument must be a new directory for the evidence.
The combined replay is run on the import-only file, never on the audit code.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import os
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Assertions required")
here = Path(__file__).resolve().parent
roots = here.parent/'research'
core = run_path(str(here/'lean_audit.py'))
fixed = ('RigidTransfer Opening Gap Prefix Anchored HighBands Peel Ends AllSizes '
         'Trace Contracted').split()
finite = ('Partners Moments Bonferroni SlotMatch FreeLabels EvenSide CyclicLoss '
          'SteinSeries SteinGradient ArcFlip EdgeCount SplitSlot SizeBias Exposure '
          'ChangedPairs ErrorSum ErrorProbability FiniteTheorem').split()
modules = fixed + finite
standard = {'propext','Classical.choice','Quot.sound'}
pivots = {'HardPetal.Fixed.rigid_replacement','HardPetal.Fixed.theorem14_fixed',
          'HardPetal.Fixed.ordinary_path','HardPetal.Fixed.Opening.contract',
          'HardPetal.Fixed.Opening.counts','PetalProbability.Match.cyclic_loss',
          'PetalProbability.Switch.cyclic_avoid','PetalProbability.theorem51_finite'}
# Types, definition bodies and constructor records use the pinned Lean version.
manifest = here/'extra-declarations.tsv'
specification = here/'extra_contracts.lean.in'


def anchors():
    assert sha256(manifest.read_bytes()).hexdigest()=='3825be7eb57ae7f5aeb2798816234d938e44c858cb470eaa23554cf4bc88fecf'
    assert sha256(specification.read_bytes()).hexdigest()=='b63bfadfc9dc9fb61b4cdabd6e90abd0f8077988a15c7e00cd235e7963c0567f'
    assert not manifest.is_symlink() and not specification.is_symlink()


def sources():
    files = {}
    for name, units in (('fixedcut',fixed),('finite',finite)):
        folder = roots/name
        expected = {folder/(x+'.lean') for x in units}
        assert set(folder.rglob('*.lean')) == expected
        for unit in units:
            path = folder/(unit+'.lean')
            assert not path.is_symlink() and path.stat().st_size>0
            src = path.read_text()
            assert not re.search(r'\b(sorry|admit|axiom|sorryAx|ofReduceBool|trustCompiler|native_decide)\b',src),unit
            assert not re.search(r'^\s*(?:unsafe|opaque|partial|extern|run_cmd|#eval)\b',src,re.M),unit
            files[unit] = path
    assert len(files)==29 and len(fixed)==11 and len(finite)==18
    return files


def output(cmd, cwd=None):
    return sp.check_output(cmd, cwd=cwd, text=True).strip()


def source_hashes(files):
    return ''.join(sha256(path.read_bytes()).hexdigest()+'  '+str(path.relative_to(Path.cwd()))+'\n'
                   for path in sorted(files.values()))


def check_imports(lines, base):
    assert len(lines)==170 and len(set(lines))==170
    assert lines==['import '+s for s in ['Lean']+base+modules]


def compile_file(src, work, env, out=None):
    args = ['lean','-j1','-o',str(work/(src.stem+'.olean')),src.name]
    result = sp.run(args, cwd=src.parent, env=env, stdout=sp.PIPE,
                    stderr=sp.STDOUT, text=True, check=False)
    if out is not None:
        out.write_text(result.stdout)
    if result.returncode or 'warning:' in result.stdout or 'error:' in result.stdout:
        print(result.stdout[:4000])
        raise RuntimeError((src.name,result.returncode))
    assert (work/(src.stem+'.olean')).stat().st_size
    return result.stdout


def record(work, env, out):
    imports=''.join('import '+mod+'\n' for mod in ['Lean']+modules)
    script=work/'AuditSupplement.lean'
    script.write_text(imports+core['body'].replace('@@', ', '.join(chr(96)+x for x in modules)))
    result=sp.run(['lean','-j1',script.name], cwd=work, env=env,
                  stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    if result.returncode:
        print(result.stdout[:3000])
        result.check_returncode()
    seen, table, dependencies, thms = [], [], Counter(), Counter()
    names=set()
    with (out/'axioms.log').open('w') as report:
        for line in result.stdout.splitlines():
            if line.startswith(('TYPE ','BODY ','PRIVATE ','IND ','CTOR ')):
                tag, mod, key, value = line.split(' ',3)
                assert mod==seen[-1] and mod in modules
                table.append('\t'.join((tag,key,sha256(value.encode()).hexdigest(),mod)))
                continue
            assert not re.search(r'warning:|error:|sorryAx|ofReduceBool|native_decide|trustCompiler',line), line
            print(line,file=report)
            if line.startswith('MODULE '):
                seen.append(line.split()[1])
            if line.startswith('AXIOM '):
                raise AssertionError(line)
            if line.startswith('THM '):
                match=re.fullmatch(r'THM (\S+) #\[(.*)\]',line)
                assert match,line
                key=match[1]
                deps=set(filter(None,match[2].split(', ')))
                assert deps<=standard,(key,deps)
                dependencies.update(deps)
                thms[seen[-1]]+=1
                names.add(key)
    assert seen==modules and set(thms)==set(modules)
    assert names>=pivots and set(dependencies)==standard
    rows=('\n'.join(sorted(table))+'\n').encode()
    (out/'declarations.tsv').write_bytes(rows)
    print('Additional modules',len(seen),'theorems incl. auxiliaries',sum(thms.values()),
          'declarations',len(table),sha256(rows).hexdigest())
    print('All transitive axiom dependencies',dict(sorted(dependencies.items())))
    assert rows==manifest.read_bytes(), 'Additional theorem or definition changed'


def run(scratch,out):
    anchors()
    out.mkdir(parents=True,exist_ok=False)
    toolchain=output(['lean','--print-prefix'],cwd='lean')
    os.environ.update(LEAN_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='',
                      PATH=toolchain+'/bin:'+os.environ['PATH'])
    base=core['sources'](False)
    assert len(base)==140 and not set(base)&set(modules)
    original=(scratch/'KnotAudit.lean').read_text().splitlines()
    assert original==['import '+mod for mod in ['Lean']+base]
    assert (scratch/'KnotAudit.olean').is_file()
    for mod in modules:
        assert not (scratch/(mod+'.olean')).exists()
    checked=sources()
    digests=source_hashes(checked)
    (out/'inputs.sha256').write_text(digests)
    project=Path('lean/.lake/build/lib/lean').resolve(strict=True)
    math=output(['lake','env','printenv','LEAN_PATH'],cwd=os.environ['MATHLIB4_DIR'])
    with TemporaryDirectory(prefix='knot-additional-') as temp:
        work=Path(temp).resolve()
        env=dict(os.environ,LEAN_PATH=f'{work}:{scratch}:{project}:{math}')
        with (out/'build.log').open('w') as report:
            for mod,path in checked.items():
                print('Additional',mod,flush=True)
                print(mod,compile_file(path,work,env),file=report)
        record(work, env, out)
        lines=original+['import '+mod for mod in modules]
        check_imports(lines,base)
        target=work/'CompletePetalAudit.lean'
        target.write_text('\n'.join(lines)+'\n')
        (out/target.name).write_bytes(target.read_bytes())
        compile_file(target,work,env)
        check_imports(target.read_text().splitlines(),base)
        run_path(str(here/'extra_mutations.py'))['run'](globals(),work,env,out,base,target)
        with (out/'fresh.log').open('w') as report:
            sp.run(['leanchecker','--fresh','--verbose',target.stem],cwd=work,env=env,check=True,
                   stdout=report,stderr=sp.STDOUT)
        replay=(out/'fresh.log').read_text()
        assert 'replaying CompletePetalAudit with --fresh' in replay
        anchors()
        assert source_hashes(sources())==digests
        check_imports(target.read_text().splitlines(),base)
        assert (out/'Contracts.lean').read_bytes()==specification.read_bytes()
        assert (out/target.name).read_bytes()==target.read_bytes()
        assert replay.count('replaying CompletePetalAudit with --fresh')==1
        print('[OK] All 140+29 proof imports and additional declarations checked.')


if __name__=='__main__':
    run(Path(sys.argv[1]).resolve(strict=True),Path(sys.argv[2]).resolve())
