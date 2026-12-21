"""Cross-check the bilingual publication sources and the two intake forms.
Run at the project root after all four manuscript sources are built.
"""
from collections import Counter
from pathlib import Path
from subprocess import check_output
import re

if not __debug__:
    raise SystemExit("Requires assertions")

base='39faee44fa77212e5dad9484d391022c863cf753'
title='Obstructions to simplifying petal diagrams of knots'
names=['Yuchen Sun','Cheng Chen']
mails=['yuchensun@stu.ouc.edu.cn','chencheng5999@stu.ouc.edu.cn']
orcid=['0009-0000-5839-061X','0009-0006-0696-5948']
keywords='Petal diagrams, unknot diagrams, torus knots, Petaluma model, monotonic simplification'
msc=['57M25','05A16','68R05']


def compact(s):
    return ' '.join(s.split())


def read(stem):
    return Path(stem).read_text()


def refs(aux):
    labels=re.findall(r'\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}',aux)
    assert len(labels)==len(dict(labels))
    return dict(labels)


def bibitems(s):
    return re.findall(r'\\bibitem\{([^}]+)\}',s)


def cites(s):
    matches=re.findall(r'\\cite(?:\[[^]]+\])?\{([^}]+)\}',s)
    return Counter(k.strip() for x in matches for k in x.split(','))


def locations(s):
    # A wrong theorem number shared by both editions also has to fail.
    items = re.findall(r'\\cite(?:\[([^]]*)\])?\{([^}]+)\}', s)
    return [(keys, compact(note.replace('~',' ')) or '-') for note,keys in items]


def baseline(f):
    return check_output(['git','show',base+':'+f],text=True)


def paired(part):
    d=['paper/'+part,'paper/zh/'+part]
    en,zh=[read(s+'.tex') for s in d]
    table=Path(__file__).with_name('locators.tsv').read_text().splitlines()
    assert table[0]=='part\tkeys\tlocator' and len(table)==47
    fixed=[(k,v) for p,k,v in (x.split('\t') for x in table[1:]) if p==part]
    assert len(fixed)=={'main':41,'supplement':5}[part]
    assert locations(en)==locations(zh)==fixed, ('citation locators',part)
    print(part, len(fixed), 'citation groups, keys, order and locators matched')
    a,b=[refs(read(s+'.aux')) for s in d]
    assert a==b and len(a)>0, (a,b)
    env=r'\\begin\{(theorem|lemma|table|figure|proof|equation\*?)\}'
    assert re.findall(env,en)==re.findall(env,zh)
    for s in en,zh:
        address='Ocean University of China, Qingdao, China' if s==en else '中国海洋大学，中国青岛'
        corr='Yuchen Sun is the corresponding author.' if s==en else '通信作者为 Yuchen Sun。'
        assert re.findall(r'\\address\{(.*?)\}',s)==[address,address]
        assert corr in re.search(r'\\thanks\{(.*)\}',s)[1]
        for n,m in zip(names,mails):
            assert r'\author{'+n+r'} \address{'+address+r'} \email{'+m+'}' in compact(s)
        assert re.findall(r'\\author\{(.*?)\}',s)==names
        assert re.findall(r'\\email\{(.*?)\}',s)==mails
        assert re.findall(r'\\label\{(.*?)\}',s)==list(a)
        assert 'pdfauthor={Yuchen Sun and Cheng Chen}' in s
        if part=='main':
            thanks=re.search(r'\\thanks\{(.*)\}',s)[1]
            assert address in thanks and r'\href{mailto:'+mails[0]+r'}{\texttt{'+mails[0]+'}}' in thanks
            assert re.findall(r'\\href\{https://orcid.org/([^}]+)\}\{([^}]+)\} \(([^)]+)\)',s)==[
                (orcid[0],orcid[0],'Y. Sun'),(orcid[1],orcid[1],'C. Chen')]
            assert all('https://orcid.org/'+n+'}{'+n+'}' in s for n in orcid)
            assert re.findall(r'\d{2}[A-Z]\d{2}',re.search(r'\\subjclass\[2000\]\{([^}]+)\}',s)[1])==msc
        else:
            assert 'Online Resource 1' in s
    assert cites(en)==cites(zh), (cites(en)-cites(zh),cites(zh)-cites(en))
    for kind in ['ref','eqref']:
        get=lambda s: Counter(re.findall(r'\\'+kind+r'\{(.*?)\}',s))
        assert get(en)==get(zh), (kind,get(en)-get(zh),get(zh)-get(en))
    ordered=[bibitems(read(p+'.bbl')) for p in d]
    assert ordered[0]==ordered[1] and set(ordered[0])==set(cites(en)), ordered
    print(part,'labels',a,'cites',cites(en),'bib order',ordered[0])
    return a,set(ordered[0])


def tex_plain(s):
    return compact(s.replace('~',' ').replace('--','–').replace(r'\(', '$').replace(r'\)', '$'))


main=read('paper/main.tex')
zh=read('paper/zh/main.tex')
portal=read('submission/SUBMISSION_PACKAGE.md')
raw=read('submission/arxiv-metadata.txt')
letter=read('submission/initial-cover-letter.tex')
front=read('submission/title-page-and-declarations.tex')
snippet=read('submission/declarations-snippet.tex')
labels,bib1=paired('main')
sup,bib2=paired('supplement')
keys=re.findall(r'^@\w+\{(.*?),',read('paper/references.bib'),re.M)
additions={'Ozawa2026','Nie2023'}
assert additions<=bib1 and len(set(keys)-additions)==16
assert len(keys)==len(set(keys))==18 and set(keys)==bib1|bib2, (keys,bib1|bib2)
assert Counter(re.findall(r'\\begin\{(theorem|lemma|table|figure)\}',main))==Counter(
    theorem=6,lemma=7,table=1,figure=2)
assert len(labels)==21 and labels['thm:four']=='1.5' and len(sup)==6
assert read('paper/supplement.tex').count(r'\begin{table}')==4
assert raw.isascii()
meta=dict(line.split(': ',1) for line in raw.splitlines())
assert meta['Title']==title and meta['Authors']==' and '.join(names)
assert meta['Primary category']=='math.GT'
assert re.findall(r'\d{2}[A-Z]\d{2}',meta['MSC-class'])==['57K10']+msc[1:]
assert meta['Comments']=='20 pages, 2 figures, 1 table, plus a 20-page supplement with 4 tables'
abstract=tex_plain(main.split(r'\begin{abstract}')[1].split(r'\end{abstract}')[0])
assert abstract==meta['Abstract'] and len(abstract)<1920
print('abstract',len(abstract),'ASCII characters,',len(abstract.split()),'space-delimited tokens')
assert 150 <= len(abstract.split()) <= 250
plain=abstract.replace('$','').replace(r'\bmod',' mod').replace(r'\mapsto',' ↦')
plain=plain.replace(r'\ge7',' ≥ 7').replace(r'\ge',' ≥')
plain=plain.replace('e^{-3}','e⁻³').replace('e^{-2}','e⁻²')
assert plain==portal.split('## 系统摘要\n\n')[1].split('\n\n')[0], plain
for text in (compact(letter),compact(front),portal,compact(main)):
    assert title in text and names[0] in text and names[1] in text and mails[0] in text
for text in (compact(front),portal,compact(main)):
    assert keywords in text and all(x in text for x in orcid + msc + mails)
assert '57K10' in portal
assert 'Ocean University of China, Qingdao, China' in front and 'Ocean University of China, Qingdao, China' in portal
assert r'Ocean University of China\\Qingdao, China' in letter
assert r'\signature{Yuchen Sun\\on behalf of both authors}' in letter
assert 'Yuchen Sun is the corresponding author and Cheng Chen is the submitting author.' in compact(letter)
assert r'\href{mailto:'+mails[0]+'}{'+mails[0]+'}' in letter
for role,n,m,o in zip(['corresponding','submitting'],names,mails,orcid):
    assert '| '+role.capitalize()+' author | '+n+' · '+m+' · ORCID '+o+' |' in portal
    assert (r'\textbf{'+n+'} ('+role+r' author)\\ \nolinkurl{'+m+r'}\\ ORCID \href{https://orcid.org/'+o+'}{'+o+'}') in compact(front)
assert re.findall(r'\d{2}[A-Z]\d{2}',front)==msc and '(2000)' in front
assert 'Primary 57K10, Secondary 05A16, 68R05' in portal
assert 'Primary 57M25, Secondary 05A16, 68R05' in portal
for identifier in orcid:
    digits=identifier.replace('-','')
    n=0
    for x in digits[:-1]:
        n=2*(n+int(x))%11
    assert '0123456789X'[(12-n)%11]==digits[-1]
assert r'\input{declarations-snippet}' in front
before=baseline('paper/main.tex')
before_zh=baseline('paper/zh/main.tex')
for now,then,markers in [(main,before,['Funding.','Competing interests.','Author contributions.',
                                       'Use of artificial intelligence.']),
                         (zh,before_zh,['经费资助','利益冲突','作者贡献','人工智能工具的使用'])]:
    for marker in markers:
        q=r'\paragraph{'+marker+'}'
        get=lambda s: s.split(q)[1].split('\n\n')[0]
        assert compact(get(now))==compact(get(then)), marker
decl=main[main.index(r'\section*{Statements and Declarations}'):main.index(r'\bibliographystyle')]
decl=re.sub(r'\\ref\{([^}]+)\}',lambda m: labels[m[1]],decl)
assert compact(decl)==compact(snippet)
for label,text in re.findall(r'\\paragraph\{([^.]+)\.\}\s*(.+?)(?=\\paragraph|\Z)',snippet,re.S):
    q='**'+label+'**\n\n'
    value=tex_plain(text)
    value=re.sub(r'\\url\{([^}]+)\}',r'<\1>',value)
    value=re.sub(r'\\path\{([^}]+)\}',r'\1',value)
    assert value==portal.split(q)[1].split('\n\n')[0], (label,value)
print('[OK] Cross-language labels, numbering, keys, citation and reference counts, author fields, declarations, portal and arXiv abstract. ORCID check digits only.')
