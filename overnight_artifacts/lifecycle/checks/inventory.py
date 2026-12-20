"""Check immutable inputs, the two legacy reports and publication outputs.
The dossier may be updated after recording the run. In this case repeat the
finish check on the same checkout with its original input and generated lists.
Only seal creates the generated list. A missing seal must fail at review.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

if not __debug__:
    raise SystemExit('Assertions required')
base = '39faee44fa77212e5dad9484d391022c863cf753'
reports = ('01_LIFECYCLE_AUDIT','02_INNOVATION_AND_OPEN_PROBLEMS','03_VERIFICATION_LOG',
           '04_VISUAL_AND_PROSE_PLAN','05_MEDJM_ACCEPTANCE_STRATEGY','REJECTED_PROPOSALS',
           'BLOCKERS_FOR_HUMAN','MORNING_REPORT')
original = ('01_AUDIT_REPORT','02_VERIFICATION_LOG')
root = Path.cwd()
art = Path('overnight_artifacts')
d = art/'lifecycle'
docs = {art/(x+'.md') for x in reports+original} | {d/'REVIEW_LEDGER.md'}
readmes = {Path('README.md'), Path('lean/HardPetalProofs/README.md'),Path('submission/SUBMISSION_PACKAGE.md')}
prefixes = ['lean','scripts','paper','submission',str(d/'checks'),str(d/'visual/options'),
            str(d/'logs/base-decls/native.tsv'),'README.md',str(d/'reviewer'),
            str(d/'research/fixedcut'),str(d/'research/finite'),str(d/'research/layers')]
generated = {Path(f'{p}.{s}') for p in ('paper/main','paper/supplement','paper/zh/main','paper/zh/supplement')
             for s in ('pdf','bbl','log','blg','aux')}
generated.update(Path(f'submission/{n}.{ext}') for n in ('initial-cover-letter','title-page-and-declarations')
                 for ext in ('pdf','log'))
generated.update(art/'diff'/f'diff_{n}.{ext}' for n in ('main','supplement')
                 for ext in ('pdf','tex','bbl','blg','log'))
generated |= {d/'visual'/(lang+'-combined.pdf') for lang in ('en','zh')}
generated |= {art/'diff'/f'old_{n}.tex' for n in ('main','supplement')} | {art/'diff/references.bib'}

def git(*args):
    return subprocess.check_output(['git',*args])

def inputs():
    def entries(*args):
        return {Path(p) for p in git('ls-files','-z',*args,'--',*prefixes).decode().split('\0') if p}
    head={Path(p) for p in git('ls-tree','-r','-z','--name-only','HEAD','--',*prefixes).decode().split('\0') if p}
    cached=entries('-c')
    assert cached==head, ('index differs from HEAD', cached^head)
    git('diff','--cached','--quiet','HEAD','--',*prefixes)
    def ephemeral(f):
        if f.name=='.DS_Store' or f.is_relative_to('lean/.lake') or f in generated:
            return True
        if f.suffix=='.pyc' and f.parent.name=='__pycache__':
            return True
        if f.parent in map(Path,('paper','paper/zh','submission')):
            return f.suffix in ('.fdb_latexmk','.fls','.log','.aux','.out','.xdv','.synctex','.gz') and (
                f.suffix!='.gz' or f.name.endswith('.synctex.gz'))
        return False
    extras={f for f in entries('--others') if not ephemeral(f)}
    assert not extras, ('untracked input',extras)
    result = cached - generated
    result = {f for f in result if f.name!='verification.log'}
    assert {d/'visual/options'/f'{k}.pdf' for k in 'ABC'} <= result
    assert d/'logs/base-decls/native.tsv' in result
    assert d/'checks/base-declarations.tsv' in result
    all_lean={f for f in result if f.suffix=='.lean' and f.name!='lakefile.lean'}
    beta={f for f in all_lean if f.is_relative_to(d/'research/fixedcut')}
    finite={f for f in all_lean if f.is_relative_to(d/'research/finite')}
    reader={d/'research/layers/LayerDump.lean'}
    assert len(beta)==11 and len(finite)==18 and reader<=all_lean
    lean=all_lean-beta-finite-reader
    assert all(f.is_relative_to('lean') for f in lean)
    assert len(all_lean-reader)==169
    assert {d/'checks'/n for n in ('extra_contracts.lean.in','extra_proofs.py',
          'extra_examples.py','extra-declarations.tsv','extra_mutations.py')}<=result
    assert {d/'reviewer'/n for n in ('pack.py','check.sh','README.md',
          'petal-review.zip','petal-review.zip.sha256')}<=result
    assert {d/'research/layers'/n for n in ('run.sh','read_python.py','compare.py','orbit.cpp')}<=result
    older={f for f in lean if f.stem not in ('TripleMove','TriplePaths','TripleTheorem')}
    assert len(lean)==140
    assert len(older)==137 and len([f for f in older if not f.stem.startswith('Shield')])==126
    assert {Path('submission/ESM_1.pdf'),Path('submission/accessible/supplement.bbl'),
            Path('submission/accessible/supplement.tex'),Path('submission/figure-alt-text.md')} <= result
    assert {Path('scripts/verify_overnight_gate.sh'),Path('lean/HardPetalProofs/units.txt')} <= result
    for f in result:
        assert f.is_file() and not f.is_symlink() and f.stat().st_size, f
        assert f.read_bytes()==git('show','HEAD:'+str(f)), ('unstaged input',f)
    # Five original checks are byte-identical. In the sixth every
    # original line must remain, verbatim and in order.
    old=git('ls-tree','-r','--name-only',base,'scripts').decode().splitlines()
    old=[f for f in old if f.endswith('.py') and f.startswith('scripts/verify_')]
    assert len(old)==6
    for name in old:
        ref=git('show',base+':'+name)
        body=Path(name).read_bytes()
        if name.endswith('_manuscript.py'):
            cursor=iter(body.splitlines())
            assert all(line in cursor for line in ref.splitlines()),name
        else:
            assert ref==body,name
    return result

def manifest(group):
    return ''.join(sha256(f.read_bytes()).hexdigest()+'  '+str(f)+'\n' for f in sorted(group))

def inspect():
    for name in original:
        f=art/(name+'.md')
        assert f.read_bytes()==git('show',base+':'+str(f)),f
    for name in ('REJECTED_PROPOSALS','MORNING_REPORT'):
        f=art/(name+'.md')
        assert f.read_bytes()!=git('show',base+':'+str(f)),f
    for name in ('MORNING_REPORT','03_VERIFICATION_LOG'):
        text=(art/(name+'.md')).read_text()
        assert '39faee4' in text and 'lifecycle/' in text and '126' in text and '137' in text,name
        assert all(str(n) in text for n in (140,16,38)), name
        assert all(str(n) in text for n in (169,29)), name
    for n in ('main','supplement'):
        assert (art/'diff'/f'old_{n}.tex').read_bytes()==git('show',base+':paper/'+n+'.tex')
    assert (art/'diff/references.bib').read_bytes()==Path('paper/references.bib').read_bytes()
    for f in docs | generated:
        assert f.is_file() and f.stat().st_size>0, f
    ledger=(d/'REVIEW_LEDGER.md').read_text()
    agents=set(re.findall(r'/root/([a-z0-9_]+)',ledger))
    assert len(agents)>=36
    links=0
    proof_docs={d/'research'/folder/'README.md' for folder in ('fixedcut','finite','layers')}
    for f in sorted((docs | readmes | proof_docs | {d/'reviewer/README.md'})-{art/(n+'.md') for n in original}):
        data=f.read_text()
        assert len(data.strip())>=300,f
        refs=set(re.findall(r'/root/([a-z0-9_]+)',data))
        refs.discard('autodl')
        assert refs<=agents,(f,refs-agents)
        for href in re.findall(r'\]\(([^)\s]+)\)',data):
            link=urlsplit(href)
            if link.scheme or not link.path:
                continue
            file=(f.parent/unquote(link.path)).resolve()
            assert file.is_relative_to(root) and file.exists(),(f,href)
            links+=1
    print('Local links checked',links,'adversarial IDs in ledger',len(agents))

if __name__=='__main__':
    action,out=sys.argv[1],Path(sys.argv[2])
    assert action in ('start','seal','finish') and out.is_dir()
    group=inputs()
    data=manifest(group)
    if action=='start':
        assert not (out/'generated.sha256').exists()
        with (out/'inputs.sha256').open('x') as stream:
            stream.write(data)
    else:
        assert (out/'inputs.sha256').read_text()==data
        inspect()
        path=out/'generated.sha256'
        current=manifest(generated)
        if action=='seal':
            with path.open('x') as stream:
                stream.write(current)
        assert path.is_file() and not path.is_symlink(), 'Missing original seal'
        assert path.read_text()==current,'Previously verified output changed'
        (out/'files.sha256').write_text(manifest(group|generated|docs))
        (out/'reports.sha256').write_text(manifest(docs))
    print('Input SHA-256 entries',len(group),'digest',sha256(data.encode()).hexdigest())
