"""Build a mathematical source archive from a pinned, committed tree.

Usage in the full repository (not the extracted archive)
  python3 -I overnight_artifacts/lifecycle/reviewer/pack.py DEST
"""
from hashlib import sha256
from pathlib import Path
import subprocess as sp
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

if not __debug__:
    raise SystemExit('Run without optimization')
here = Path(__file__).resolve().parent
root = here.parents[2]
checks = 'overnight_artifacts/lifecycle/checks/'
version = '6cc38bd6568156194ef67b044a4f28d5a6fe7868'

def git(*cmd):
    return sp.check_output(['git', *cmd], cwd=root)

def members():
    names = git('ls-tree','-r','--name-only',version).decode().splitlines()
    files = {p for p in names if
             (p.startswith('lean/') and p.endswith('.lean')) or
             (p.startswith('scripts/verify_') and p.endswith('.py')) or
             (p.startswith(checks) and p.endswith('.cpp'))}
    assert sum(p.endswith('.lean') for p in files)==141 # including lakefile
    assert sum(p.endswith('.py') for p in files)==16
    assert sum(p.endswith('.cpp') for p in files)==4
    files.update('lean/'+s for s in ('lean-toolchain','lake-manifest.json','HardPetalProofs/units.txt',
                                      'HardPetalProofs/verify.sh'))
    files.update('paper/'+s for s in ('main.tex','supplement.tex','zh/main.tex','zh/supplement.tex',
                                      'zh/cmex10','zh/cmsy10','zh/cmsy9','references.bib'))
    files.update(checks+s for s in ('block_colors.py','contraction.py','extension.py','lean_audit.py',
                                    'base-declarations.tsv','shield-axioms.log.xz'))
    files.add('overnight_artifacts/lifecycle/logs/base-decls/native.tsv')
    more = 'overnight_artifacts/lifecycle/research/'
    for subdir, size in [('fixedcut',11),('finite',18)]:
        modules = {p for p in names if p.startswith(more+subdir+'/') and p.endswith('.lean')}
        assert len(modules)==size
        files.update(modules)
    files.update(more+'layers/'+s for s in ('compare.py','read_python.py','run.sh','LayerDump.lean','orbit.cpp'))
    files.update(checks+s for s in ('extra_examples.py','extra_proofs.py','extra_mutations.py',
                                    'extra_contracts.lean.in','extra-declarations.tsv'))
    assert sum(p.endswith('.lean') for p in files)==171 # 169, lakefile and layer reader
    assert sum(p.endswith('.cpp') for p in files)==5
    assert files<=set(names)
    entries = {}
    for p in sorted(files):
        entries[p] = git('show',version+':'+p)
        assert entries[p]==(root/p).read_bytes(), ('Working copy differs',p)
    for name in ('check.sh','README.md'):
        entries[name] = (here/name).read_bytes()
    entries['REVISION']=(version+'\n').encode()
    entries['SHA256SUMS']=''.join(sha256(d).hexdigest()+'  '+p+'\n'
                                   for p,d in sorted(entries.items())).encode()
    return entries

def run():
    out=Path(sys.argv[1])
    entries=members()
    with ZipFile(out,'x',compression=ZIP_DEFLATED) as z:
        for p,d in sorted(entries.items()):
            info=ZipInfo(p,(2026,12,20,0,0,0))
            info.create_system=3
            info.external_attr=(0o100755 if p.endswith('.sh') else 0o100644)<<16
            z.writestr(info,d,compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(out) as z:
        assert z.namelist()==sorted(entries) and z.testzip() is None
        assert all(z.read(k)==v for k,v in entries.items())
    print(sha256(out.read_bytes()).hexdigest(),out.name, len(entries), 'files',out.stat().st_size,'bytes')

if __name__=='__main__':
    run()
