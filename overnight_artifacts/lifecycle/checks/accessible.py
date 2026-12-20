"""Make and audit a tagged reader edition, retaining the pdfLaTeX submission files.

Usage from the repository root:
    python3 -I overnight_artifacts/lifecycle/checks/accessible.py OUTPUT_DIR [--write]
Use a current paper/supplement.bbl. The baseline aux is rebuilt from scratch.
VERAPDF is the path to the CLI. The conformance test covers machine-verifiable rules.
"""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
import os,re,sys,unicodedata
from shutil import copyfile
from subprocess import run,check_output,STDOUT
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as xml
import pymupdf as pdf
from pypdf import PdfReader
from runpy import run_path
bookmarks=run_path(str(Path(__file__).with_name("bookmarks.py")))

if not __debug__:
    raise SystemExit('Assertions required')
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
p=Path('paper')
dest=Path('submission/accessible')
product=dest.parent/'ESM_1.pdf'
refresh='--write' in sys.argv
if refresh:
    dest.mkdir(exist_ok=True)
# All changes to the reader edition are here. In particular the two
# empty upper-left array entries must survive in the MathML rows.
s=(p/'supplement.tex').read_text()
s='\n'.join(l for l in s.splitlines() if not l.startswith((r'\pdfglyphtounicode',r'\usepackage[T1]')))
s=r'\DocumentMetadata{lang=en-US,pdfstandard=ua-2,tagging=on,tagging-setup={math/setup={mathml-SE,mathml-AF},float/here}}'+'\n'+s
s=s.replace(r'\begin{tabular}',r'\tagpdfsetup{table/header-rows=1,table/header-columns=1}'+'\n'+r'\begin{tabular}')
for macro in ('big','Big'):
 s=s.replace(chr(92)+macro+'l',r'\left').replace(chr(92)+macro+'r',r'\right')
# An explicit intercolumn \quad creates an empty MathML data cell.
assert s.count(r'@{}l@{\quad}l@{}')==1
s=s.replace(r'@{}l@{\quad}l@{}',r'@{}ll@{}')
s=s.replace("amsmath,amssymb,booktabs","amsmath,unicode-math,booktabs")
s=s.replace("  & |u|=7",r" \text{layer} & |u|=7").replace(" &1&2&3&4&5",r" \text{crossing}&1&2&3&4&5")
note=r'Online Resource 1. Yuchen Sun is the corresponding author.'
s=s.replace(r'\thanks{'+note+'}','')
s=s.replace(r'\maketitle',r'\maketitle'+'\n'+r'{\centering\small '+note+r'\par}')
s=s.replace(r'\begin{document}',r'''\makeatletter
\newcommand{\ESMbookmark}[3][0]{%
 \bookmark[level=#1,dest={\HyperDestNameFilter{#3.#1}}]{#2}%
 \hyper@anchorstart{#3.#1}\hyper@anchorend}
\makeatother
\begin{document}''')
for i,m in enumerate(re.findall(r'\\subsection\*\{([^}]+)\}',s)):
 line=r'\subsection*{'+m+'}'
 s=s.replace(line,line+'\n'+r'\ESMbookmark[2]{'+m+'}{sub'+str(i)+'}')
s=s.replace(r'\bibliographystyle',r'\ESMbookmark[1]{References}{bib}'+'\n'+r'\bibliographystyle')
assert s.count(r'\ESMbookmark[2]')==19 and s.count('table/header-rows=1')==4
assert s.count(r'\left')>=11 and not re.search(r'\\[bB]ig[lr]',s)
assert all(s.count(r'\text{'+word+'}')==1 for word in ('layer','crossing'))
header=[(1 if a=='section' else 2,b) for a,b in re.findall(
    r'\\(section|subsection)\*?\{([^}]+)\}',s)]+[(1,'References')]
assert len(header)==24
expected={'supplement.tex':(s+'\n').encode(),'supplement.bbl':(p/'supplement.bbl').read_bytes()}
for name,contents in expected.items():
    if refresh:
        (dest/name).write_bytes(contents)
    assert contents==(dest/name).read_bytes()
    print(name,sha256(contents).hexdigest())


def build(tmp):
    for name in expected:
        copyfile(dest/name,tmp/name)
    for step in range(3):
        with (out/f'pass-{step}.log').open('wb') as w:
            run(['lualatex','-recorder','-halt-on-error','-interaction=nonstopmode','supplement.tex'],
                cwd=tmp,stdout=w,stderr=STDOUT,check=True)
    for name in ('supplement.log','supplement.aux','supplement.fls','supplement-luamml-mathml.html',
                 'supplement.pdf'):
        copyfile(tmp/name,out/name)
    for file in ('supplement.log','pass-2.log'):
        log=(out/file).read_text(errors='replace')
        bad=[row for row in log.splitlines() if re.search(
            r'(?i)^!|underfull|overfull|warning[: (]|undefined|multiply defined|missing character|mathml missing',row)]
        assert not bad,(file,bad[:5])
    def labels(aux):
        return re.findall(r'\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}',aux)
    with TemporaryDirectory(prefix='baseline-') as job:
        d=Path(job)
        for name in expected:
            copyfile(p/name,d/name)
        for i in range(3):
            with (out/f'baseline-{i}.log').open('wb') as w:
                run(['pdflatex','-halt-on-error','-interaction=nonstopmode','supplement.tex'],
                    cwd=d,stdout=w,stderr=STDOUT,check=True)
        original=(d/'supplement.aux').read_text()
        (out/'baseline.aux').write_text(original)
    now=(out/'supplement.aux').read_text()
    assert labels(now)==labels(original) and len(labels(now))==6
    def bib(tex):
        return re.findall(r'\\bibcite\{([^}]+)\}\{(\d+)\}',tex)
    assert bib(now)==bib(original) and len(bib(now))==5
    print('Final LuaLaTeX log clean. Labels and bibliography',labels(now),bib(now))


def children(o):
    v=o.get('/K',[])
    return [k.get_object() for k in (v if isinstance(v,list) else [v])]


def role(o):
    return o.get('/S') if isinstance(o,dict) else None


def audit_structure(rd):
    root=rd.root_object
    assert root['/Lang']=='en-US' and root['/MarkInfo']['/Marked'].value
    assert root['/ViewerPreferences']['/DisplayDocTitle'].value
    tree=root['/StructTreeRoot']
    assert '/ParentTree' in tree
    byrole=defaultdict(list)
    def visit(o):
        if role(o):
            byrole[role(o)].append(o)
            for k in children(o):
                visit(k)
    for c in children(tree):
        visit(c)
    assert len(byrole['/Document'])==1
    assert len(byrole['/section'])==5 and len(byrole['/subsection'])==19
    assert len(byrole['/Caption'])==len(byrole['/Table'])==len(byrole['/float'])==4
    assert len(byrole['/Link'])==13
    shapes=[]
    blank_cells=set()
    empty_sets=set()
    def contents(o):
        if role(o)=='/Formula':
            file=o['/AF'][0].get_object()
            return [''.join(''.join(xml.fromstring(file['/EF']['/F'].get_data()).itertext()).split())]
        return [item for c in children(o) if role(c) for item in contents(c)]
    for num,tb in enumerate(byrole['/Table'],1):
        rows=children(tb)
        width=len(children(rows[0]))
        blank=0
        for i,row in enumerate(rows):
            assert role(row)=='/TR' and len(children(row))==width
            for j,cell in enumerate(children(row)):
                if i*j==0:
                    scope='/Both' if i==j else '/Column' if not i else '/Row'
                    assert role(cell)=='/TH' and tree['/ClassMap'][cell['/C']]['/Scope']==scope
                else:
                    assert role(cell)=='/TD'
                if not children(cell):
                    assert j==3 and i
                    blank+=1
                    blank_cells.add((num,i,j))
                if '∅' in contents(cell):
                    empty_sets.add((num,i,j))
        shapes.append((len(rows),width,blank))
    assert empty_sets=={(1,4,3),(1,5,3),(1,6,3),(1,6,4),(1,7,3),(1,7,4)},empty_sets
    assert blank_cells==({(2,i,3) for i in (1,5,6,7,8,14,15,16,17,18,19,20)}|
                         {(3,i,3) for i in (1,4,5,6,7,8,9,10,11,12,13,14)}),blank_cells
    print('Empty-set and blank cells in tables',sorted(empty_sets),sorted(blank_cells))
    assert shapes==[(8,5,0),(21,4,12),(17,4,12),(6,6,0)]
    assert len(byrole['/TR'])==52 and len(byrole['/TH'])==67 and len(byrole['/TD'])==161
    for f in byrole['/float']:
        assert role(children(f)[0])=='/Caption'
        parent=f['/P']
        while role(parent)!='/section':
            parent=parent['/P']
        assert parent in byrole['/section']
    print('Table rows, columns and empty range cells',shapes,'TH=67 TD=161')
    formulas=byrole['/Formula']
    assert len(formulas)==len(byrole['/math'])==1212, (len(formulas),len(byrole['/math']))
    mm='{http://www.w3.org/1998/Math/MathML}'
    def identity(a):
        assert a.tag.startswith(mm)
        value=(a.text or '').strip()
        assert '?' not in value and '\ufffd' not in value
        return (a.tag[len(mm):],value,tuple(sorted(a.attrib.items())),tuple(map(identity,a)))
    html=(out/'supplement-luamml-mathml.html').read_text()
    emitted=[identity(xml.fromstring(k)) for k in re.findall(r'<math[ >].+?</math>',html,re.S)]
    def compare(element,node):
        # Text inside the structure tree is marked PDF page content (MCIDs).
        # Only the tags, order and MathML attributes are compared here.
        assert role(node)=='/'+element.tag[len(mm):]
        attr=node.get('/A')
        attrs={k[1:]:str(v) for k,v in attr.get_object().items()
               if k not in ('/NS','/O')} if attr is not None else {}
        assert attrs==element.attrib,(attrs,element.attrib)
        items=[k for k in children(node) if role(k)]
        assert len(items)==len(element)
        for a,b in zip(element,items):
            compare(a,b)
    af,txt,arrays,cells=[],[],[],[]
    for f in formulas:
        assert [role(c) for c in children(f)].count('/math')==1
        refs=f['/AF']
        assert len(refs)==1
        stream=refs[0].get_object()
        assert stream['/AFRelationship']=='/Supplement'
        m=xml.fromstring(stream['/EF']['/F'].get_data())
        assert m.tag==mm+'math'
        compare(m,next(c for c in children(f) if role(c)=='/math'))
        af.append(identity(m))
        txt.append(''.join(''.join(m.itertext()).split()))
        for tab in m.iter(mm+'mtable'):
            arrays.append([len(row.findall(mm+'mtd')) for row in tab.findall(mm+'mtr')])
            cells.append([[''.join(''.join(c.itertext()).split()) for c in row]
                          for row in tab.findall(mm+'mtr')])
    assert Counter(af)==Counter(emitted)
    assert arrays[2]==[5]*6 and arrays[4:10]==[[6]*2,[6]*6,[4]*6,[2]*2,[4]*5,[6]*4],arrays
    assert cells[7]==[['(𝑐𝑗,8𝑗)⟶(𝑐𝑗,8𝑗+8),','(𝑐𝑗,8𝑗+8)⟶(𝑐𝑗+1,8𝑗+8),'],
                      ['(𝑐𝑛+𝑗,8𝑗+4)⟶(𝑐𝑛+𝑗+1,8𝑗+4),','(𝑐𝑛+𝑗+1,8𝑗+4)⟶(𝑐𝑛+𝑗+1,8𝑗+12).']],cells[7]
    print('S3 directed edges',cells[7])
    assert len(arrays)==12 and len(byrole['/mtable'])==12 and arrays[10:]==[[3,3],[3,3]], arrays
    assert [[len(children(r)) for r in children(t)] for t in byrole['/mtable']]==arrays
    assert all(txt) and txt.count('∅')==6 and '𝑔∘(𝑔−1ℎ)' in txt
    assert all(key in txt for key in ('𝐼11,15−','𝐼7,16+','(2,0),(0,2,6),(14,14),(16,12)',
                                      '𝐻(𝑤)=max{𝑁+4,𝐻(𝑝)}','T+XT−'))
    symbols=''.join(txt)
    assert set('⌊⌋ℤℙ∫↦∘⋂≤𝔼≠')<=set(symbols)
    assert 'layer|𝑢|=7' in symbols and 'crossing12345' in symbols
    assert '𝐴𝐷1𝑂𝑈𝑂𝑈𝑂𝐵𝐷2𝑈𝑂𝑈𝑂𝑈' in symbols
    print(len(formulas),'formula structures with matching embedded XML,',
          len(arrays),'mathematical arrays and equation layouts, six empty sets')
    print('Rows of MathML arrays',arrays)
    return sha256(repr(af).encode()).hexdigest()


def normalized(t):
    return re.sub('[^a-z0-9]','',unicodedata.normalize('NFKC',t).casefold())


def audit(path,stem):
    info=check_output(['pdfinfo',path],text=True)
    assert re.search(r'^Tagged:\s+yes$',info,re.M)
    fonts=check_output(['pdffonts',path],text=True)
    assert 'Type 3' not in fonts and all(z.split()[-5:-2]==['yes','yes','yes'] for z in fonts.splitlines()[2:])
    (out/(stem+'-fonts.txt')).write_text(fonts)
    raw=check_output(['pdftotext',path,'-'],text=True)
    assert '??' not in raw and '\ufffd' not in raw
    for word in ('Yuchen Sun','Cheng Chen','Online Resource 1',
                 'yuchensun@stu.ouc.edu.cn','chencheng5999@stu.ouc.edu.cn'):
        assert normalized(word) in normalized(raw)
        if '@' in word:
            assert word in ''.join(raw.split())
    rd=PdfReader(path)
    assert rd.metadata.author=='Yuchen Sun and Cheng Chen'
    assert rd.metadata.title=='Supplement to Obstructions to simplifying petal diagrams of knots'
    structure=audit_structure(rd)
    print(stem,'MathML digest',structure)
    anchors=rd.named_destinations
    assert len(anchors)==79 and all(k.startswith('supp-') for k in anchors),len(anchors)
    with pdf.open(path) as doc:
        assert len(doc)==20,len(doc)
        landmarks=bookmarks['check'](doc,rd,p/'supplement.tex',tagged=True)
        toks=[normalized(p.get_text()) for p in doc]
        toc=doc.get_toc(False)
        assert [(l,t) for l,t,i,act in toc]==header
        assert [row[2] for row in toc]==sorted(row[2] for row in toc)
        for l,t,i,act in toc:
            key=act['nameddest']
            assert key in anchors and rd.get_destination_page_number(anchors[key])+1==i
            assert normalized(t) in toks[i-1],(i,t)
        print('Bookmark target pages verified against text',[i for l,t,i,act in toc])
        refs=Counter()
        links=[]
        for pg in doc:
            for link in pg.get_links():
                assert pg.rect.contains(link['from'])
                links.append((pg.number,tuple(link['from']),link.get('uri'),link.get('page'),
                              str(link.get('to')),link.get('nameddest')))
                if 'uri' in link:
                    assert link['uri']=='https://arxiv.org/abs/2610.01596'
                    refs['URL']+=1
                    continue
                key=link['nameddest']
                assert key in anchors and rd.get_destination_page_number(anchors[key])==link['page']
                if key.startswith('supp-table.'):
                    label=pg.get_textbox(link['from']).strip().split()[0]
                    assert label in ('S1','S2','S3','S4'),label
                    target=doc[link['page']]
                    y=target.rect.height-float(anchors[key]['/Top'])
                    words=[x[4] for x in target.get_text('words') if y-2<=x[1]<=y+16]
                    assert words[:2]==['Table',label+':'],(key,words)
                refs[key]+=1
        assert refs['URL']==1 and sum(refs.values())==13
        assert len([k for k in refs if k.startswith('supp-cite.')])==5
        assert sorted(refs[k] for k in refs if k.startswith('supp-table.'))==[1,1,2,2]
        assert refs['supp-equation.1']==1
        print(len(anchors),'anchors',refs)
        digests=[pg.get_pixmap(dpi=144).digest.hex() for pg in doc]
        print(stem,'20 page pixel digest',sha256(''.join(digests).encode()).hexdigest())
    report=out/(stem+'-ua2.xml')
    with report.open('wb') as w:
        run([os.environ['VERAPDF'],'--flavour','ua2','--format','xml',path],
            stdout=w,check=True)
    tree=xml.parse(report)
    assert len(tree.findall('.//validationReport'))==1
    validation=tree.find('.//validationReport')
    assert validation.get('isCompliant')=='true' and validation.get('jobEndStatus')=='normal'
    detail=validation.find('details')
    assert detail.get('failedRules')=='0' and detail.get('failedChecks')=='0'
    assert int(detail.get('passedChecks'))>100000
    print('veraPDF UA-2 machine checks',detail.attrib)
    return structure,refs,digests,toks,links,landmarks


if __name__=='__main__':
    with TemporaryDirectory(prefix='reader-') as tmp:
        build(Path(tmp))
    candidate=out/'supplement.pdf'
    rebuilt=audit(candidate,'rebuilt')
    if refresh:
        copyfile(candidate,product)
    assert audit(product,'release')==rebuilt
    print('ESM_1.pdf',sha256(product.read_bytes()).hexdigest())
    print('[OK] Tagged supplement, embedded math, scopes, destinations, reading copy and fresh build.')
