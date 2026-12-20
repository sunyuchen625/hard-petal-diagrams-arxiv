"""Match the internal distribution note to the exact checks and rendered tables.

Use Python 3, PyMuPDF and Poppler, from the complete repository. This
tests the data, publication links and placement. It cannot prove a limit.
"""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
import re
import pymupdf

if not __debug__:
    raise SystemExit('Assertions required.')

here=Path(__file__).resolve().parent
folder=here/'cover'
logs=here.parent/'logs/cover'
tex=folder/'distribution.tex'
pdf=folder/'distribution.pdf'


def table_data(run):
    results={}
    counts={}
    seen=Counter()
    for row in run.splitlines():
        if m:=re.fullmatch(r'k (\d) (\{.*\})',row):
            stat=literal_eval(m[2])
            key=int(m[1])
            assert 1<=key<=4
            if set(stat)=={'multisets','nonzero'}:
                assert 0<stat['nonzero']<=stat['multisets']
                seen['ordinary',key]+=1
                continue
            assert set(stat)=={'total','admissible','through_second'}
            seen['marked',key]+=1
            v=(key,stat['total'],stat['admissible'],stat['through_second'])
            assert counts.setdefault(key,v)==v
        if m:=re.fullmatch(r"condition ([AD]) 2 w-1 ([^]]+]) exp\(1\) times Pr\(h=1\) .*",row):
            seen['condition',m[1]]+=1
            t=literal_eval(m[2])
            assert t[0]=='0' and t[3:]==['-1','0']
            assert results.setdefault(m[1],tuple(t[1:3]))==tuple(t[1:3])
    assert seen==Counter({(s,i):2 for s,items in [('ordinary',range(1,5)),('marked',range(1,5)),('condition','AD')] for i in items})
    assert set(results)=={'A','D'} and set(counts)==set(range(1,5))
    assert '[OK] All 3150 positive cells' in run
    assert 'The two distinct internal edges of L_0 and L_2 share vertex 3.' in run
    assert '[OK] Distribution note (all).' in run
    letters=[]
    sizes=[]
    for n in range(5,16,2):
        first=(logs/f'spectrum1-{n}.tsv').read_bytes()
        assert first==(logs/f'inverse1-{n}.tsv').read_bytes()
        group=Counter()
        keys=set()
        for row in first.splitlines():
            size,t,y,l,short,b,status,w=map(int,row.split())
            assert size==n and 0<=status<=3 and w>0
            key=(t,y,l,short,b,status)
            assert key not in keys
            keys.add(key)
            group['A']+=w
            if t==0:
                group['C']+=w
            if t>short:
                group['extra']+=w
            assert not status or t>=2
            if t<=1 and status<2:
                group['one']+=w
            group[status]+=w
        sizes.append(len(keys))
        assert group['A']==sum(group[x] for x in range(4))
        letters.append((n,group['A'],group[0]+group[1],group['C'],group['extra']))
    assert sizes==[1,4,20,135,754,2236]
    for f,num in (('pos2.tbl',766),('fam3.tbl',11838)):
        assert len((logs/f).read_text().splitlines())==num
        assert f'Exact agreement for all {num} keys' in run
    return (results,list(counts[k] for k in range(1,5)),letters,
            [sum(group[x] for x in (1,2,3)),group[2],group[3],group[1],group['one']])


def sections(doc):
    pieces=doc.split('\f')
    if pieces and not pieces[-1].strip():
        pieces.pop()
    assert len(pieces)==11
    for i,p in enumerate(pieces,1):
        assert re.search('^'+str(i)+r'\. [A-Z]',p,flags=re.M)
        assert not any(x in p for x in ('\ufffd','??','\x00'))
    return pieces


def rows(s):
    return [tuple(map(int,line.strip().replace(',','').split())) for line in s.splitlines() if line.strip()]


def review(source,pages,data):
    ab,shapes,census,special=data
    agreement=[(letter,*ab[letter]) for letter in ('A','D')]
    block=source.split(r'\begin{array}{c|cc}',1)[1].split(r'\end{array}',1)[0].split(r'\hline',1)[1]
    assert [tuple(x.strip().split('&')) for x in block.split(r'\\') if x.strip()]==agreement
    assert re.findall(r'\b([AD]) +(\d+/\d+) +(\d+/\d+) *$',pages[0],flags=re.M)==agreement
    blocks=re.findall(r'\\midrule(.+?)\\bottomrule',source,flags=re.S)
    assert len(blocks)==3
    assert rows(blocks[0].replace('&',' ').replace('\\\\',''))==shapes
    assert rows(blocks[2].replace('&',' ').replace('\\\\',''))==census
    assert rows(pages[5].split('feasible with',1)[1].split('\n',1)[1].split('Here feasibility',1)[0])==shapes
    assert rows(pages[10].split('τ0',1)[1].split('\n',1)[1].split('At N',1)[0])==census
    for item in ('3,150','766','11,838'):
        assert '$'+item.replace(',','{,}')+'$' in source
        assert item in pages[10].split('All counts',1)[1]
    paragraph=pages[10].split('At N',1)[1].split('All counts',1)[0]
    assert [int(v.replace(',','')) for v in re.findall(r'\d{1,3}(?:,\d{3})+',paragraph)]==special
    text=source.split('At $N=15$',1)[1].split('All counts',1)[0].replace('{,}',',')
    assert re.findall(r'\$(\d[\d,]*)\$',text)==[f'{v:,}' for v in special]
    for n in special:
        assert source.count(f'{n:,}'.replace(',','{,}'))==1
    printed=pages[7].split('weight per base',1)[1].split('The first two',1)[0]
    assert [''.join(r.split()) for r in printed.splitlines() if r.strip()]==[
        '1,524,35oritsreflectionv2','2,414,35oritsreflectionv','314,251','315,24w2']
    original=blocks[1].replace('\\\\','')
    assert [r.strip() for r in original.splitlines() if r.strip()]==[
        r'1,5&24,35\ \text{or its reflection}&v^2',r'2,4&14,35\ \text{or its reflection}&v',
        '3&14,25&1','3&15,24&w^2']


def main():
    run=(logs/'covercheck2').read_text()
    assert (logs/'covercheck2.exit').read_text().strip()=='0'
    data=table_data(run)
    source=tex.read_text()
    layout=check_output(['pdftotext','-layout',str(pdf),'-']).decode()
    pages=sections(layout)
    review(source,pages,data)
    swap=source.replace('415{,}350{,}600','SWAP').replace(
        '33{,}328{,}890','415{,}350{,}600').replace('SWAP','33{,}328{,}890')
    for label,s,p in (
        ('coefficient prefix',source.replace('73/8','73/80'),pages),
        ('exit order',swap,pages),
        ('reflection',source.replace(r'\ \text{or its reflection}','',1),pages),
        ('extracted denominator',source,sections(layout.replace('73/8','73/80'))),
        ('missing cell',source.replace('33,748',''),pages),
        ('adjacent values',source.replace('53/4&73/8','73/8&53/4'),pages),
        ('weight',source.replace('15,24&w^2','15,24&w'),pages),
        ('shorten shape row',source,sections(layout.replace('1,355',''))),
        ('wrong total',source,sections(layout.replace('5,493,481,382','5,493,481,383'))),
        ('one extra row',source,sections(layout.replace('911,803,610','911,803,610\n17 1 2 3 4')))):
        try:
            review(s,p,data)
        except AssertionError:
            print('Rejected',label)
        else:
            raise AssertionError(label)
    assert layout==(logs/'probprint4out/distribution.txt').read_text()
    out=check_output(['pdffonts',str(pdf)]).decode().splitlines()[2:]
    assert out and all(re.search(r'yes\s+yes\s+yes\s+\d+\s+\d+$',s) for s in out)
    names=set()
    with pymupdf.open(pdf) as doc:
        for p in doc:
            for x in p.get_text('words'):
                assert pymupdf.Rect(x[:4]) in p.rect
            for link in p.get_links():
                names.add(link.get('file') or link['uri'])
    expected={s.replace('\\#','#') for s in re.findall(r'\\href\{([^}]+)\}',source)}
    assert names==expected and len(names)==8 and (folder/'../exchanges/isolation.pdf').is_file()
    print('Pages',len(pages),'font entries',len(out),'distinct link targets',len(names))
    for f in (Path(__file__),tex,pdf,logs/'covercheck2',logs/'probprint4out/distribution.txt'):
        print(sha256(f.read_bytes()).hexdigest(),f.name)
    print('[OK] Table rows, conditional coefficients and counts in the 11-page note.')


if __name__=='__main__':
    main()
