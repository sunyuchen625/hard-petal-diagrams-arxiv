"""Build flat English source archives and test each from its own empty directory.
Run from the project root after compiling main.tex and supplement.tex.
Use --write to refresh candidate archives. By default check existing files.
Use --medjm-only to build and check just the two journal archives.
"""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
from shutil import copyfile, which
from subprocess import check_output, run, STDOUT
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipInfo, ZipFile, ZIP_DEFLATED
import pymupdf as pdf
from pypdf import PdfReader
from runpy import run_path

bookmarks=run_path(str(Path(__file__).with_name("bookmarks.py")))

if not __debug__:
    raise SystemExit('Requires assertions')
paper = Path('paper')
dest = Path('submission/packages')
out = Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True, parents=True)
if '--write' in sys.argv:
    dest.mkdir(exist_ok=True)
parts = ('main','supplement')
files = {p+'.'+s:(paper/(p+'.'+s)).read_bytes() for p in parts for s in ('tex','bbl')}
files['references.bib'] = (paper/'references.bib').read_bytes()
release = {'main':20,'supplement':20}
exe = Path(which('pdflatex')).absolute()
line = check_output([str(exe),'--version'], text=True).splitlines()[0]
print(exe,line,flush=True)
ref = '--same-engine' in sys.argv
year = '2026' if ref else sys.argv[sys.argv.index('--year')+1]
assert year in ('2021','2025','2026') and 'TeX Live '+year in line
finder = exe.with_name('kpsewhich')
def kp(key):
    return Path(check_output([str(finder),'-var-value='+key],text=True).strip()).resolve(strict=True)
dist,sysvar,tree=map(kp,('TEXMFDIST','TEXMFSYSVAR','TEXMFROOT'))
assert dist.name=='texmf-dist' and tree.parent!=tree
print('Verified distribution and format roots',dist,sysvar,tree,flush=True)

def linkset(page):
    return [(x['kind'],x.get('uri'),x.get('nameddest'),x.get('page'),
             str(x.get('to')),tuple(x['from'])) for x in page.get_links()]

def inline(key):
    src = files[key+'.tex']
    # In amsart the style command also selects the printed label format.
    tag = b'\\bibliography{references}'
    bbl = files[key+'.bbl'].rstrip(b'\n')
    assert src.count(tag)==1 and bbl.count(b'\\begin{thebibliography}')==1
    data = src.replace(tag,bbl)
    assert data.replace(bbl,tag)==src
    return {key+'.tex':data}

def emit(name,group):
    data = BytesIO()
    with ZipFile(data,'w') as z:
        for f,body in group.items():
            assert Path(f).name==f and f.endswith(('.tex','.bbl','.bib'))
            item=ZipInfo(f)
            item.create_system=3
            item.external_attr=0o100644 << 16
            z.writestr(item,body,compress_type=ZIP_DEFLATED,compresslevel=9)
    target=dest/name
    if '--write' in sys.argv:
        target.write_bytes(data.getvalue())
    # Check the member bytes, not the zlib compression algorithm of the host.
    with ZipFile(target) as real:
        assert real.testzip() is None and real.namelist()==list(group)
        assert {f:real.read(f) for f in group}==group
    print(sha256(target.read_bytes()).hexdigest(),str(target),list(group),flush=True)
    return target

def labelmap(s):
    return re.findall(r'\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}',s)

def compiled(d,key,label):
    rawpaths=set()
    for i in range(3):
        with (d/f'pass-{i}').open('wb') as writer:
            job=run([exe,'-shell-restricted','-recorder','-file-line-error','-interaction=nonstopmode',
                     '-halt-on-error',key+'.tex'],cwd=d,stdout=writer,stderr=STDOUT)
        if job.returncode:
            print((d/f'pass-{i}').read_text(errors='replace')[-2000:])
            job.check_returncode()
        used=(d/(key+'.fls')).read_text()
        rawpaths.update(r[6:] for r in used.splitlines() if r.startswith('INPUT '))
    log=(d/(key+'.log')).read_text(errors='replace')
    warnings=[x for x in log.splitlines() if re.search(
        r'Underfull|Overfull|Warning|warning[: (]|Missing character|undefined|multiply defined',x)]
    print(label,key,'final log',warnings,flush=True)
    assert not warnings
    aux=(d/(key+'.aux')).read_text()
    assert labelmap(aux)==labelmap((paper/(key+'.aux')).read_text())
    assert set(re.findall(r'\\bibcite\{([^{}]+)\}',aux))==set(
        re.findall(r'\\bibitem\{([^{}]+)\}',files[key+'.bbl'].decode()))
    # Verify the fonts and the actual packages opened by the requested engine.
    paths = {(d/p).resolve() for p in rawpaths}
    assert any(p.is_relative_to(dist) for p in paths)
    assert any(p.is_relative_to(sysvar) and p.name=='pdflatex.fmt' for p in paths)
    bad=[str(p) for p in paths if not (p.is_relative_to(dist) or p.is_relative_to(sysvar)
         or p==tree/'texmf.cnf' or p.is_relative_to(d))]
    assert not bad,bad[:4]
    result=d/(key+'.pdf')
    raw=check_output(['pdffonts',str(result)],text=True)
    assert len(raw.splitlines())>3 and 'Type 3' not in raw
    assert all(row.split()[-5]=='yes' for row in raw.splitlines()[2:])
    text=check_output(['pdftotext',str(result),'-'],text=True)
    assert '??' not in text and '\ufffd' not in text
    with pdf.open(result) as doc,pdf.open(paper/(key+'.pdf')) as baseline:
        assert len(doc)==len(baseline)==release[key]
        r=PdfReader(result)
        targets=bookmarks['check'](doc,r,paper/(key+'.tex'))
        if ref:
            other=PdfReader(paper/(key+'.pdf'))
            assert targets==bookmarks['outline'](other)
            def anchors(rd):
                return {k:bookmarks['anchor'](rd,x) for k,x in rd.named_destinations.items()}
            assert anchors(r)==anchors(other)
            for a,b in zip(doc,baseline):
                assert a.rect==b.rect and a.get_text()==b.get_text()
                assert a.get_pixmap(dpi=144).digest==b.get_pixmap(dpi=144).digest
                assert linkset(a)==linkset(b)
        print(label,key,len(doc),'pages',len(labelmap(aux)),'labels',
              '144 dpi rendering and text matched' if ref else 'cross-version check',flush=True)
    for ext in ('pdf','log','aux','fls'):
        copyfile(d/(key+'.'+ext),out/(label+'-'+key+'.'+ext))

jobs = [('medjm-main',inline('main')),('medjm-supplement',inline('supplement'))]
if '--medjm-only' not in sys.argv:
    jobs.append(('arxiv-sources',files))
for label,group in jobs:
    with TemporaryDirectory(prefix='knots-source-') as folder:
        td=Path(folder)
        with ZipFile(emit(label+'.zip',group)) as z:
            z.extractall(td)
        for key in parts:
            if key+'.tex' in group:
                compiled(td,key,label)
                if label=='arxiv-sources':
                    assert (td/(key+'.bbl')).read_bytes()==files[key+'.bbl']
if '--medjm-only' in sys.argv:
    print('[OK] Two MedJM source archives. Independent builds from the two single-entry ZIP files.')
else:
    print('[OK] Three source archives. Two independent single-entry jobs and two top-level jobs in article order.')
