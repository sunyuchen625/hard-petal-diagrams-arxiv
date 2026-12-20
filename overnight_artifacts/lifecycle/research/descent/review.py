"""Read the seven tables/arrays in source and PDF against exact computation.

Rebuild the paper trail before opening these extracts. This compares the numbers,
not the validity of the limiting arguments. Use Python 3, Poppler and PyMuPDF.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from subprocess import check_output
import pymupdf as fitz
import re
import sys

if not __debug__:
    raise SystemExit('Assertions required.')

here=Path(__file__).resolve().parent
store=here.parents[1]/'logs'/'descent'
steps=run_path(str(here/'examples.py'))
pages=(1,6,8,10,11,13,14)


def recompute():
    log=(store/'jcheck3').read_text()
    assert (store/'jcheck3.exit').read_text().strip()=='0'
    assert 'Matched 86 patterns and 774 literal slot counts' in log
    assert 'Circular coefficients [1, -4, 0, 20/3]' in log
    assert 'joint -x**2 + 2*x + 1 given E -5*x**2 - 4*x + 1' in log
    edges=[]
    sums=[]
    leads=[]
    contacts=[]
    pairweights=[]
    table={k:[] for k in pages}
    for row in log.splitlines():
        if m:=re.fullmatch(r'Pair distance (\d+) gap counts (\{.*\}) leading (\S+) next (\S+)',row):
            d=int(m[1])
            H=literal_eval(m[2])
            value=Q(m[3])
            if d<=5:
                txt=','.join('H'+str(k)+'='+str(z) for k,z in sorted(H.items()))
                table[8].append((str(d) if d<5 else '≥5',d+5,d+1,txt,value))
            if d<5:leads.append(value)
            if d>=5:assert value==1 and Q(m[4])==16
        if m:=re.fullmatch(r'Conditional (.+) leading (\d+) next (\d+) incident ([0-9,]+) A relative (-?\d+)',row):
            data=literal_eval(m[1])
            if len(data)!=3:
                assert len(data) in (2,4) and m[5]=='-4'
                continue
            i,j,h=data[-1]
            assert h is None
            edges.append((i,j))
            a,b,c=int(m[2]),int(m[3]),int(m[5])
            sums.append(b+a*c)
            table[10].append(('{%d,%d}'%(i,j),a,b,m[4],c))
        if m:=re.fullmatch(r'Double trigger (\d) (\d) weight (\d+)',row):
            pairweights.append(int(m[3]))
        if m:=re.fullmatch(r'Extra exits (\(.*\)) (\[.*\]) weights (\d+),(\d+)',row):
            actions=literal_eval(m[1])
            both=literal_eval(m[2])
            a,b=both[1]
            assert both[0]==(-b,-a)
            weight=int(m[3])+int(m[4])
            label=('{±%d,±%d}' if a else '{%d,±%d}')%(a,b)
            contacts.append((a,label,actions,weight))
    assert leads==[1,Q(1,2),Q(1,3),Q(1,2)] and len(pairweights)==6
    assert edges==[(0,2),(2,4),(-1,1),(3,5)] and len(contacts)==3
    for _,label,actions,weight in sorted(contacts):
        table[11].append((label,','.join('s'+str(v) for v in actions),weight))
    ab=-1-(sum(leads)+Q(16-4-9,2))+Q(1,6)+8+6-1
    one=sum(sums)-sum(pairweights)-sum(leads[:2])+sum(z for _,_,a,z in contacts if len(a)==1)
    delay=sum(z for _,_,a,z in contacts if len(a)==2)
    A=Q(20,3)
    assert (ab,one,delay)==(Q(25,3),Q(47,2),6)
    table[1]=[('A',1,-4,0,A),('A∩B',0,1,Q(3,2),ab),('R',1,-5,Q(-3,2),A-ab),
              ('J=1',0,0,6,one),('J=2',0,0,0,delay),('3≤J<∞',0,0,0,0),('D',1,-4,-6,A-one-delay)]
    mapping={0:1,1:0,3:4,4:3}
    for d in range(1,5):
        def change(x,y):
            return '{%d,%d}'%tuple(sorted(mapping.get(z,z) for z in (x,y)))
        table[6].append(change(d,d+4)+','+change(d+1,d+3))
    table[6]=[('',*table[6])]
    records=(store/'distance2/distance.tsv').read_bytes()
    assert sha256(records).hexdigest()=='22f12512251e514d22368954d86930de12e626bef3c9c4fd1f1a6a4060461798'
    for n in range(5,16,2):
        c=Counter()
        for row in records.splitlines():
            k,_,d,_,_,weight=map(int,row.split())
            if n==k and d>0:c[d]+=weight
        best=max(c,default=0)
        form=lambda x:format(x,',')
        table[13].append((n,form(c[1]),form(c[2]),form(sum(v for d,v in c.items() if d>=3)),
                         best or '—',form(c[best])))
    manual,q=steps['first']()
    steps['second']()
    for j,p,x,a,b,r in manual:
        join=lambda v:','.join(map(str,v))
        table[14].append((j,p,x,a,join(b),join(r)))
    table[14].append((7,q,'Deletepositions3,4'))
    assert list(map(len,table.values()))==[7,1,5,4,3,6,8]
    assert sum(len(row) for group in table.values() for row in group)==175
    assert sum(map(len,headers.values()))==35
    return {k:[tuple(map(str,row)) for row in v] for k,v in table.items()}


def tidy(t):
    for x,y in [(r'\ ',''),(r'\texttt',''),(r'\multicolumn{4}{c}',''),(r'\{','«'),(r'\}','»'),
                ('{',''),('}',''),('«','{'),('»','}'),('$',''),('_',''),('---','—'),
                (r'\cap','∩'),(r'\le','≤'),(r'\ge','≥'),(r'\infty','∞'),(r'\pm','±'),('−','-')]:
        t=t.replace(x,y)
    return ''.join(t.split())


headers={
    1:('Event','1','u','u^2','u^3'),
    6:('d','1','2','3','4'),
    8:('Distanced','s','g','Nonzerocounts','Coefficient'),
    10:('Edge','First','Next','Incidentweights','Correction'),
    11:('Extraedge','Shortestroute','Cubicweight'),
    13:('N','J=1','J=2','3≤J<∞','Maximum','Count'),
    14:('Step','Word','x','a','Bases','Rejected')
}


def routes(page14,page15,tex=False):
    def plain(t):
        if tex:
            t=t.replace(r'\qquad','').replace(r'\,','').replace(r'\ ','').replace(r'\text{or}','or').replace('$','')
        return ''.join(t.split())
    a,b=plain(page14),plain(page15)
    for w in ('026AC37B158E9D4','0268E37B15AC9D4','D378E46B15AC902'):
        assert a.count(w)==1
    assert 'UVUWZWTorVUVWZWT.' in a
    assert 'U=(7,9,3),V=(7,8,5),W=(8,14,3),Z=(8,13,5),T=(9,3,3).' in a
    assert 'H=(6,5,3)' in b and '(UVUorVUV)(WZWorZWZ)T.' in b
    assert 'Thefifth,UVWUZWT,' in b
    b=b.replace(r'\cdot','·')
    assert 'page14has3·2·3·3·2·3=324possiblesequencesofbases,' in b
    assert ('Amongthe180wordswithJ=7atsize15,exactly60haveoneshortestsequence,'
            '60havethreeand60havefive.') in b
    if tex:assert b.count(r'\includegraphics{routes.pdf}')==1


def match_tex(src,expected):
    sections=re.split(r'\\head\{[0-9]+\. ',src)
    assert len(sections)==16
    for i in pages:
        art=sections[i]
        start,end=(r'\hline',r'\end{array}') if i==6 else (r'\midrule',r'\bottomrule')
        assert art.count(start)==art.count(end)==1
        head=r'\begin{array}{c|cccc}' if i==6 else r'\toprule'
        assert art.count(head)==1
        row=art.split(head)[1].split(start)[0].strip()
        assert row.endswith(r'\\')
        assert tuple(tidy(s) for s in row[:-2].split('&'))==headers[i]
        body=art.split(start)[1].split(end)[0]
        rows=[tuple(tidy(c) for c in s.split('&')) for s in body.split(r'\\') if s.strip()]
        assert rows==expected[i],(i,rows,expected[i])
    routes(sections[14],sections[15],True)


def tokens(line):
    return re.findall(r'[A-F0-9]{15}|[0-9]+|[^\s]',line.replace('−','-'))


def read_table(page,i,expected,thumb):
    lines=[s['rect'] for s in page.get_drawings() if s['rect'].width>100 or i==6]
    assert len(lines)==3
    box=fitz.Rect(min(x.x0 for x in lines)-5,min(x.y0 for x in lines)-5,
                  max(x.x1 for x in lines)+5,max(x.y1 for x in lines)+5)
    rows=[s for s in page.get_text(clip=box,sort=True).splitlines() if s.strip()]
    assert len(rows)==1+len(expected[i])
    assert tidy(rows[0])==''.join(headers[i]).replace('^','')
    for row,ref in zip(rows[1:],expected[i],strict=True):
        # Numeric tokens are separated, so (1,23) and (12,3) cannot coincide.
        assert tokens(row)==tokens(' '.join(ref)),(i,row,ref)
    if thumb is not None:
        pic=page.get_pixmap(dpi=300,colorspace=fitz.csGRAY,clip=box,alpha=False)
        outfile=thumb/f'distance-{i:02d}.png'
        if outfile.exists():assert outfile.read_bytes()==pic.tobytes()
        else:pic.save(outfile)
    print('Matched page',i,'rows',len(expected[i]),'cells',sum(map(len,expected[i])))
    return rows


def main():
    assert len(sys.argv) in (2,3)
    folder=Path(sys.argv[1])
    pdf=folder/'distance.pdf'
    src=(here/'distance.tex').read_text()
    assert (folder/'distance.tex').read_text()==src
    thumb=Path(sys.argv[2]) if len(sys.argv)>2 else None
    if thumb is not None:thumb.mkdir(exist_ok=True)
    data=recompute()
    match_tex(src,data)
    edits=[('25/3','25/30'),('-137/6','137/6'),('415,350,600','415,350,601'),
                    ('2,318,550','2,318,551'),('1280','1820'),('0,0,1,1,1,1','0,1,0,1,1,1'),
                    ('024B9E6137C8AD5','024B9E6137CA8D5'),('s_1,s_2','s_2,s_1'),
                    (r'\{4,7\}',r'\{4,8\}'),('9,11,13','11,13'),
                    ('Cubic weight','Weight'),('H=(6,5,3)','H=(6,5,4)'),
                    ('(8,14,3)','(8,13,3)'),('UVWUZWT','UVUWZWT'),
                    ('have three and 60','have four and 60'),('=324','=325'),('=324','=3240'),
                    (r'2\cdot3=324',r'3\cdot3=324'),('the 180 words','the 190 words'),
                    ('with $J=7$ at size 15','with $J=6$ at size 15')]
    assert len(edits)==20
    for old,new in edits:
        changed=src.replace(old,new)
        assert src!=changed,old
        try:match_tex(changed,data)
        except AssertionError:continue
        raise AssertionError(('Accepted changed cell',old,new))
    print('Rejected',len(edits),'source changes including headers, operations and counts.')
    layout=check_output(['pdftotext','-layout',str(pdf),'-']).decode()
    out=check_output(['pdffonts',str(pdf)]).decode().splitlines()[2:]
    assert out and all(re.search(r'yes\s+yes\s+yes\s+\d+\s+\d+$',s) for s in out)
    chunks=layout.split('\f')
    assert len(chunks)==16 and not chunks[-1].strip()
    if (folder/'distance.txt').is_file():
        assert (folder/'distance.txt').read_text()==layout
    seen=[]
    with fitz.open(pdf) as doc:
        assert len(doc)==15
        for i,p in enumerate(doc,1):
            for word in p.get_text('words'):
                assert fitz.Rect(word[:4]) in p.rect
            seen.extend(t['uri'] for t in p.get_links())
            assert re.search(r'^ *'+str(i)+r'\. [A-Z]',chunks[i-1],re.M)
            assert not any(x in chunks[i-1] for x in ('??','\ufffd','\x00'))
            if i in pages:read_table(p,i,data,thumb)
            if i==15:
                xobj=p.get_xobjects()
                assert len(xobj)==1 and xobj[0][2]==0 and len(p.get_images())==0
                embedded=doc.xref_stream(xobj[0][0]).strip()
                with fitz.open(folder/'routes.pdf') as standalone:
                    assert len(standalone)==1 and embedded==standalone[0].read_contents().strip()
                assert len(p.get_drawings())>=33
                print('Identical embedded and standalone drawing commands:',len(embedded),'bytes.')
    assert set(seen)=={'https://math.colgate.edu/~integers/g11/g11.pdf#page=4'}
    routes(chunks[13],chunks[14])
    print('Page count 15, fonts',len(out),'target',*seen)
    for path in (Path(__file__),here/'distance.tex',pdf):
        print(sha256(path.read_bytes()).hexdigest(),path.name)
    print('[OK] All seven source tables and PDF extracts agree with the distance checks.')


if __name__=='__main__':
    main()
