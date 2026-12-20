"""Concatenate like a two-file submission and compare every link with both originals.
The two local previews exercise the merger below. A portal may use a different merger.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from pypdf import PdfReader, PdfWriter
import pymupdf as pdf
import sys
from runpy import run_path

outline=run_path(str(Path(__file__).with_name("bookmarks.py")))["outline"]

if not __debug__:
    raise SystemExit('Assertions required')
out = Path(sys.argv[1])
out.mkdir(exist_ok=True,parents=True)

def annotations(rd,i,offset):
    row=[]
    for ref in rd.pages[i].get('/Annots',[]):
        ann=ref.get_object()
        assert ann['/Subtype']=='/Link'
        action=ann['/A']
        if action['/S']=='/URI':
            row.append((action['/URI'],None))
        else:
            assert action['/S']=='/GoTo'
            name=action['/D']
            page=rd.get_destination_page_number(rd.named_destinations[name])
            assert 0<=page<len(rd.pages)
            row.append((name,page+offset))
    return row

def resolved(page,offset):
    return [(x.get('uri',x.get('nameddest')),x['page']+offset if 'page' in x else None)
            for x in page.get_links()]

def boxes(page):
    return [(tuple(x['from']),str(x.get('to')),x.get('zoom')) for x in page.get_links()]

for key,d,n,expected in [('en',Path('paper'),40,133),('zh',Path('paper/zh'),30,123)]:
    paths=[d/'main.pdf',d/'supplement.pdf']
    if len(sys.argv)>2:
        assert len(sys.argv)==3
        if key!='en':
            continue
        paths=[Path(sys.argv[2])/('arxiv-sources-'+q+'.pdf') for q in ('main','supplement')]
    sources=[PdfReader(p) for p in paths]
    a,b=[set(r.named_destinations) for r in sources]
    assert not a & b, sorted(a & b)
    assert b and all(x.startswith('supp-') for x in b)
    added = {'cite.Ozawa2026','cite.Nie2023'}
    assert added <= a and len((a | b) - added) == expected
    expected += len(added)
    writer=PdfWriter()
    for r in sources:
        writer.append(r)
    writer.add_metadata({'/Title':sources[0].metadata.title,'/Author':sources[0].metadata.author})
    path=out/(key+'-combined.pdf')
    writer.write(path)
    target=PdfReader(path)
    assert set(target.named_destinations)==a|b and len(a|b)==expected
    assert outline(target)==outline(sources[0])+outline(sources[1],len(sources[0].pages))
    bookmarks=[]
    total=Counter()
    with pdf.open(path) as result:
        assert len(result)==len(target.pages)==n
        offset=0
        for p,src in zip(paths,sources):
            for name,anchor in src.named_destinations.items():
                dest=target.named_destinations[name]
                assert target.get_destination_page_number(dest)==src.get_destination_page_number(anchor)+offset
                for field in ('/Type','/Left','/Top','/Right','/Bottom','/Zoom'):
                    assert dest.get(field)==anchor.get(field),(name,field)
            with pdf.open(p) as initial:
                bookmarks.extend([l,t,i+offset] for l,t,i in initial.get_toc())
                for i,page in enumerate(initial):
                    merged=result[i+offset]
                    assert merged.rect==page.rect
                    assert merged.get_text()==page.get_text()
                    assert merged.get_pixmap(dpi=144).digest==page.get_pixmap(dpi=144).digest
                    jump=annotations(src,i,offset)
                    assert jump==resolved(page,offset)==annotations(target,i+offset,0)==resolved(merged,0)
                    assert boxes(page)==boxes(merged)
                    total.update('URI' if k is None else 'Goto' for _,k in jump)
                offset+=len(initial)
        assert offset==n and bookmarks==result.get_toc()
        assert total['Goto'] and total['URI']
    print(key,n,'pages',len(bookmarks),'bookmarks',expected,'targets',dict(total),
          'SHA256',sha256(path.read_bytes()).hexdigest())
print('[OK] No collisions. Named destinations, links, bookmarks, text and 144 dpi page rasters preserved.')
