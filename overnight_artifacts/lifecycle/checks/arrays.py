"""Render unnumbered displays with array environments from the *actual* PDFs.
Color in a short-lived copy finds the rectangles, never the output pixels.
Run from a finished six-document build tree containing the aux and bbl files.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copytree
from subprocess import run, STDOUT
import re
import sys
import pymupdf as pdf


def spans(p):
    return [s for block in p.get_text("rawdict", flags=pdf.TEXTFLAGS_RAWDICT & ~pdf.TEXT_PRESERVE_IMAGES)['blocks']
            for line in block['lines'] for s in line['spans']]


def locations(p):
    return [(c['origin'][0],c['origin'][1]) for s in spans(p) for c in s['chars']
            if c['c'].strip() and not c.get('synthetic',False)]


def render(lang, src, temp, name, out):
    target = temp / (name+'.tex')
    src_pdf = pdf.open(src/(name+'.pdf'))
    text = target.read_text()
    key = r'\usepackage[hidelinks]{hyperref}'
    assert key in text
    text = text.replace(key,r'\usepackage{xcolor}'+'\n'+key)
    indices=[]
    def replace(m):
        indices.append(text[:m.start()].count('\n'))
        return r'{\color[RGB]{255,'+str(20*len(indices))+',0}'+m[0]+'}'
    text = re.sub(r'\\begin{array}.*?\\end{array}',replace,text,flags=re.S)
    assert len(indices)==text.count(r'\begin{array}')>0
    target.write_text(text)
    engine = 'pdflatex' if lang=='en' else 'xelatex'
    with (temp/'array-run.log').open('w') as log:
        proc=run([engine,'-halt-on-error','-interaction=nonstopmode',name+'.tex'],
                 cwd=temp,stdout=log,stderr=STDOUT)
    if proc.returncode:
        print((temp/'array-run.log').read_text()[-1400:])
        proc.check_returncode()
    marked=pdf.open(temp/(name+'.pdf'))
    assert len(src_pdf)==len(marked)
    regions={}
    for a,b in zip(src_pdf,marked):
        for s in spans(b):
            if s['color']//65536!=255 or s['color']%256:
                continue
            i=round((s['color']//256%256)/20)
            assert 1<=i<=len(indices)
            if i not in regions:
                regions[i]=(a.number,pdf.Rect(s['bbox']))
            assert regions[i][0]==a.number
            regions[i][1].include_rect(s['bbox'])
    assert set(regions)==set(range(1,len(indices)+1)),regions
    for i,(p,rect) in sorted(regions.items()):
        visible = src_pdf[p]
        actual=locations(visible)
        ghost=locations(marked[p])
        selected=[(x,y) for x,y in ghost if rect.contains(pdf.Point(x,y))]
        missing=[(x,y) for x,y in selected if not any(abs(x-X)<.15 and abs(y-Y)<.15 for X,Y in actual)]
        assert selected and not missing, (lang,name,i,len(selected),len(missing),missing[:3])
        left=max(100,min(rect.x0,visible.rect.width-rect.x1)-11)
        box=pdf.Rect(left,rect.y0-2,visible.rect.width-left,rect.y1+3)
        assert box.contains(rect), rect
        dest=out / f'{lang}-{name}-{i}.png'
        visible.get_pixmap(clip=box,dpi=300,colorspace=pdf.csGRAY).save(str(dest))
        print(dest,src/(name+'.tex'),indices[i-1],p+1,'verified glyph origins',len(selected),box)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    out = Path(sys.argv[1])
    out.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp)/'paper'
        copytree('paper',tmp)
        for lang,sub in [('en',''),('zh','zh')]:
            for name in ['main','supplement']:
                render(lang,Path('paper')/sub,tmp/sub,name,out)
