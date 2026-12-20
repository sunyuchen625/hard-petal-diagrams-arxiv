"""Check titles, nesting, anchor page and a short strip of the actual page at every bookmark."""
from pathlib import Path
import re
import unicodedata

if not __debug__:
    raise SystemExit('Requires assertions')

def normalized(s):
    return re.sub(r'[\W_]','',unicodedata.normalize('NFKC',s).casefold())

def anchor(r,d,offset=0):
    return (r.get_destination_page_number(d)+offset,)+tuple(
        str(d.get(k)) for k in ('/Type','/Left','/Top','/Right','/Bottom','/Zoom'))

def outline(r,offset=0):
    def rows(items,level):
        for x in items:
            if isinstance(x,list):
                yield from rows(x,level+1)
            else:
                yield (level,x['/Title'],anchor(r,x,offset))
    return list(rows(r.outline,1))

def check(doc,r,source,tagged=False):
    src=Path(source)
    supp=src.stem=='supplement'
    assert supp or src.stem=='main'
    sections=re.findall(r'^\\(section|subsection)(\*?)\{([^{}]+)\}',src.read_text(),re.M)
    headings=[]
    main=sub=0
    for command,star,title in sections:
        level=1 if command=='section' else 2
        prefix=''
        if not star:
            if level==1:
                main+=1
                sub=0
                prefix=('S' if supp else '')+str(main)+'. '
            else:
                sub+=1
                prefix=f'{main}.{sub}. '
        headings.append((level,title if tagged else prefix+title))
    headings.append((1,'参考文献' if 'zh' in src.parts else 'References'))
    assert len(headings)==(24 if supp else 15)
    rows=doc.get_toc(False)
    assert [(l,t) for l,t,_,_ in rows]==headings
    assert [i for _,_,i,_ in rows]==sorted(i for _,_,i,_ in rows)
    anchors=r.named_destinations
    targets=[]
    for level,title,i,where in rows:
        assert 1<=i<=len(doc) and where['page']==i-1
        dest=anchors[where['nameddest']]
        fields=anchor(r,dest)
        targets.append((level,title,fields))
        assert fields[0]==i-1 and fields[1]=='/XYZ'
        pg=doc[i-1]
        assert pg.rotation==0 and pg.cropbox==pg.mediabox
        y=pg.rect.height-float(dest['/Top'])
        assert 0<=y<pg.rect.height
        shown=''.join(x[4] for x in pg.get_text('words') if y-7<=x[1]<=y+27)
        assert normalized(title) in normalized(shown),(title,i,y,shown)
    assert targets==outline(r)
    print('Bookmarks checked at target coordinates',src,len(headings))
    return targets
