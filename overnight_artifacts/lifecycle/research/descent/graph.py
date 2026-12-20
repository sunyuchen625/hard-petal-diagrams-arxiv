"""Rebuild every plotted edge allowing even cuts with m>0."""
from collections import Counter,defaultdict,deque
from pathlib import Path
from runpy import run_path
from hashlib import sha256
from itertools import product
import re
import sys
if not __debug__:
    raise SystemExit('Assertions required.')

here=Path(__file__).resolve().parent
data=run_path(str(here/'examples.py'))
s='026AC37B158E9D4'
start=tuple(int(x,16) for x in s)
marks=dict(U=(7,9,3),V=(7,8,5),W=(8,14,3),Z=(8,13,5),T=(9,3,3),H=(6,5,3))
prefix=['','U','V','UV','VU','UVU','UVW','UVH','UVUW','UVUZ',
        'UVWH','UVUWZ','UVUZW','UVUWZW','UVUWZWT']
show,unit=data['show'],data['unit']


def follow(p,code):
    for letter in code:
        assert not unit(p)
        p=data['apply'](p,marks[letter])
    return p


def cuts(p):
    assert sorted(p)==list(range(15))
    out=defaultdict(set)
    for c in range(15):
        shifted=[(x-c)%15 for x in p]
        for b in range(15):
            u=shifted[b+1:]+shifted[:b]
            pairs={tuple(sorted((a,z))) for a,z in zip(u[::2],u[1::2],strict=True)}
            for m in range(12):
                for w in range(m+2,14):
                    if (m,w+1) not in pairs or (m+1,w) not in pairs:continue
                    if any((m+1<x<w)!=(m+1<y<w) for x,y in pairs):continue
                    f={m:m+1,m+1:m,w:w+1,w+1:w}
                    q=tuple((c+f.get(x,x))%15 for x in shifted)
                    out[q].add((b,c,m,w))
    assert set(out)=={q for q,_ in data['edges'](p)}
    assert all(len(group)==13*len({b for b,c,m,w in group}) for group in out.values())
    for group in out.values():
        for b in {u for u,_,_,_ in group}:
            assert len({c for u,c,m,w in group if u==b})==13
            assert sum(u==b and m==0 for u,c,m,w in group)==2
    return out


def first():
    cur=tuple(data['example']['starting_word'])
    records=[]
    for j,move in enumerate(data['example']['steps_b_c_w']):
        q=data['apply'](cur,move)
        admissible=cuts(cur)[q]
        records.append(len({b for b,c,m,w in admissible}))
        cur=q
    assert records==[3,2,3,3,2,3,1]
    from math import prod
    assert prod(records)==324
    print('First example: 324 base sequences, 13 cuts per base, two with m=0.')


def graph():
    words=[follow(start,path) for path in prefix]
    assert len(set(words))==len(words)==15
    assert [j for j,p in enumerate(words) if unit(p)]==[14]
    graph=defaultdict(dict)
    for j,p in enumerate(words[:-1]):
        for q,permitted in cuts(p).items():
            k=words.index(q)
            op,=[a for a,(b,c,w) in marks.items() if (b,c,0,w) in permitted]
            assert follow(p,op)==q and k!=j
            if k<j:assert graph[k][j]==op
            graph[j][k]=op
        options=data['options'](p)
        failed={x for x,z in options.items() if not z and x[1]!=2}
        assert failed==({1:{(12,4)},11:{(8,4)}}.get(j,set()))
        print(j,show(p),prefix[j] or '.',sorted(graph[j].items()))
    graph[14]={13:'T'}
    assert graph[13][14]=='T' and sum(len(v) for v in graph.values())==36
    for a,neighbors in graph.items():
        for b,op in neighbors.items():assert graph[b][a]==op
    return graph


def distances(g,j):
    queue=deque([j])
    depth={j:0}
    while queue:
        v=queue.popleft()
        for u in g[v]:
            if u not in depth:
                depth[u]=depth[v]+1
                queue.append(u)
    assert len(depth)==15
    return depth


def expected(g):
    left,right=distances(g,0),distances(g,14)
    assert [left[i] for i in range(15)]==list(map(len,prefix)) and left[14]==7
    out={}
    routes=defaultdict(set)
    routes[0].add('')
    for i in range(15):
        for j,letter in sorted(g[i].items()):
            if j<i:continue
            assert left[i]+1==left[j]
            style='via' if left[i]+1+right[j]==7 else 'off'
            out[i,j]=(style,letter)
            for code in routes[i]:routes[j].add(code+letter)
    assert len(out)==18 and {e for e,(x,_) in out.items() if x=='off'}=={(3,7),(7,10),(6,10)}
    assert routes[14]=={x+y+'T' for x,y in product(['UVU','VUV'],['WZW','ZWZ'])}|{'UVWUZWT'}
    return out


def check(src,desired):
    nodes=re.findall(r'\\node\[(\w+)\] \(p(\d+)\) at \(([-.0-9]+),([-.0-9]+)\) \{(\d+)\};',src)
    assert len(nodes)==src.count(r'\node[')==15
    positions={}
    for role,i,x,y,label in nodes:
        assert i==label and int(i) not in positions
        positions[int(i)]=(float(x),float(y))
        assert role=={'0':'origin','14':'finish'}.get(i,'state')
    assert set(positions)==set(range(15)) and len(set(positions.values()))==15
    pat=r'\\draw\[(via|off)(?:,[^]]+)?\] \(p(\d+)\) -- node\[op\] \{\$([A-Z])\$\} \(p(\d+)\);'
    records=re.findall(pat,src)
    assert len(records)==src.count(r'\draw[')==18
    assert {(int(u),int(v)):(style,op) for style,u,op,v in records}==desired
    assert all(positions[u][0]<positions[v][0] for u,v in desired)
    assert 'via/.style={draw=black,line width=.92pt}' in src and 'dash pattern=on' in src
    return positions


def geometry(words,desired,places):
    nodes={int(v[4]):((v[0]+v[2])/2,(v[1]+v[3])/2) for v in words if v[4].isdigit()}
    assert set(nodes)==set(range(15))
    x0,y0=nodes[0]
    for i,(x,y) in places.items():
        u,v=nodes[i]
        assert abs(x0+18.8*x*72/25.4-u)<0.20 and abs(y0-10*y*72/25.4-v)<0.20
    pool=[v for v in words if not v[4].isdigit()]
    for (u,v),(_,letter) in desired.items():
        x,y=[(a+b)/2 for a,b in zip(nodes[u],nodes[v],strict=True)]
        near=[s for s in pool if abs((s[0]+s[2])/2-x)<2.5 and abs((s[1]+s[3])/2-y)<2.5]
        assert len(near)==1 and near[0][4]==letter
        pool.remove(near[0])
    assert not pool


def verify_output(folder,expected_graph,places):
    from PIL import Image
    import pymupdf
    from subprocess import check_output
    name=folder/'routes.pdf'
    fonts=check_output(['pdffonts',str(name)]).decode().splitlines()[2:]
    assert fonts and all(re.search(r'yes\s+yes\s+yes\s+\d+\s+\d+$',s) for s in fonts)
    with pymupdf.open(name) as doc:
        assert len(doc)==1
        p=doc[0]
        words=p.get_text('words')
        assert Counter(s[4] for s in words)==Counter(map(str,range(15)))+Counter(
            letter for _,letter in expected_graph.values())
        assert all(pymupdf.Rect(s[:4]) in p.rect for s in words)
        geometry(words,expected_graph,places)
        swapped=[list(s) for s in words]
        i,j=[next(k for k,s in enumerate(words) if s[4]==op) for op in 'UV']
        swapped[i][4],swapped[j][4]=swapped[j][4],swapped[i][4]
        assert Counter(s[4] for s in words)==Counter(s[4] for s in swapped)
        try:geometry(swapped,expected_graph,places)
        except AssertionError:print('Rejected a U/V substitution preserving the letter counts.')
        else:raise AssertionError('Wrong edge positions.')
        for j,a in enumerate(words):
            for b in words[j+1:]:
                assert not pymupdf.Rect(a[:4]).intersects(pymupdf.Rect(b[:4]))
        print('Vector figure, words',len(words),'embedded font resources',len(fonts))
    tif=folder/'routes.tif'
    with Image.open(tif) as img:
        assert img.mode=='L' and img.n_frames==1 and img.tag_v2[259]==1
        assert img.info['dpi']==(600,600) and img.getextrema()==(0,255)
        w,h=img.size
        print('TIFF',img.size,'grayscale 8 bit 600 dpi, uncompressed.')
    with Image.open(folder/'routes.png') as img:
        assert img.mode=='L' and all(abs(2*a-b)<=1 for a,b in zip(img.size,(w,h),strict=True))
    for path in (here/'routes.tikz',here/'routes.tex',name,tif,folder/'routes.png'):
        print(sha256(path.read_bytes()).hexdigest(),path.name)


def main():
    first()
    expected_graph=expected(graph())
    src=(here/'routes.tikz').read_text()
    places=check(src,expected_graph)
    edits=[('{$U$}','{$V$}'),(r'\draw[off]',r'\draw[via]'),(' (p12);',' (p11);'),
           ('{14};','{13};'),('node[op]','node[wrong]'),('finish] (p14)','state] (p14)')]
    assert len(edits)==6
    for old,new in edits:
        changed=src.replace(old,new,1)
        assert src!=changed
        try:check(changed,expected_graph)
        except AssertionError:continue
        raise AssertionError(('Ignored diagram defect',old,new))
    print('Rejected',len(edits),'figure changes.')
    verify_output(Path(sys.argv[1]),expected_graph,places)
    print('[OK] All 18 edges of the stopped graph, five shortest routes.')


if __name__=='__main__':
    assert len(sys.argv)==2
    main()
