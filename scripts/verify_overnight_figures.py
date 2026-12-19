"""Check the printed TikZ coordinates, pairing arcs, traversal and overpasses."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import re


def coordinates(path):
    return [(F(x), F(y)) for x, y in re.findall(r'\(([\d.]+),([\d.]+)\)', path)]


def draw(panel, style):
    return [coordinates(s) for s in re.findall(r'\\draw\['+re.escape(style)+r'\] ([^;]+);',panel)]


def column_paths(N):
    n = N//2
    c = [(i*(n+1))%N for i in range(N)]
    A = [(0,0)]
    B = [(c[n],4)]
    for j in range(n):
        A.append((c[j], 8*j+8))
        B.append((c[n+j+1], 8*j+4))
        if j < n-1:
            A.append((c[j+1], 8*j+8))
            B.append((c[n+j+1], 8*j+12))
    A.extend([(N+1,8*n),(N+1,3),(c[n],3),(c[n],4)])
    B.extend([(c[-1],8*n-3),(N+2,8*n-3),(N+2,0),(0,0)])
    return A, B


def contains(segment, pt):
    return all(min(a,b) <= x <= max(a,b) for a,b,x in zip(*segment,pt))


def direction(edge):
    (x,y),(u,v) = edge
    assert (x==u) != (y==v)
    return (u>x)-(u<x), (v>y)-(v<y)


def projection(panel, n):
    names = 'first', 'second'
    paths = [draw(panel,s)[0] for s in names]
    expected = column_paths(n)
    levels = sorted({y for path in paths for x,y in path})
    rows = sorted({y for path in expected for x,y in path})
    assert len(rows)==len(levels)
    scale = dict(zip(levels,rows))
    assert [[(x,scale[y]) for x,y in path] for path in paths] == list(expected)
    [dotted] = draw(panel,'initial')
    assert [(x,scale[y]) for x,y in dotted] == [
        (expected[1][0][0],4),(expected[1][0][0],4*(n-1)),
        (expected[1][-5][0],0),(expected[1][-5][0],4*(n-2))]
    edges = [list(zip(path,path[1:])) for path in paths]
    loop = edges[0]+edges[1]
    assert all(e[1]==f[0] for e,f in zip(loop,loop[1:]+loop[:1]))
    assert len(set(e[0] for e in loop))==len(loop)
    for e,f in combinations(loop,2):
        for s,t in ((e,f),(f,e)):
            for pt in s:
                assert pt in t or not contains(t,pt)
    over = {}
    for side,style in enumerate(names):
        for path in draw(panel,style+',gap'):
            assert not len(path)%2
            for u,v in zip(path[::2],path[1::2]):
                pt = tuple((x+y)/2 for x,y in zip(u,v))
                assert pt not in over
                assert any(contains(e,u) and contains(e,v) for e in edges[side])
                over[pt]=side
    for side,style in enumerate(names):
        arrows = draw(panel,style+',flow')
        assert len(arrows)==2
        for arrow in arrows:
            assert any(all(contains(e,x) for x in arrow) and direction(e)==direction(arrow)
                       for e in edges[side])
            assert all(not contains(arrow,x) for x in over)
            for dx,dy in dotted[::2]:
                assert not min(a[0] for a in arrow) <= dx <= max(a[0] for a in arrow)
    hits = [[],[]]
    for (s,i,e),(t,j,f) in combinations([(s,i,e) for s in (0,1)
                                         for i,e in enumerate(edges[s])],2):
        v,w = direction(e),direction(f)
        if v[0]*w[1]==v[1]*w[0]:
            continue
        x,y = (f[0][0],e[0][1]) if v[0] else (e[0][0],f[0][1])
        if (x,y) in e+f or not (contains(e,(x,y)) and contains(f,(x,y))):
            continue
        assert (s,t)==(0,1)
        side = over[x,y]
        sign = (1-2*side)*(v[0]*w[1]-v[1]*w[0])
        assert sign == (1 if n==9 else -1)
        for k,idx,segment in ((s,i,e),(t,j,f)):
            distance = abs(segment[0][0]-x)+abs(segment[0][1]-y)
            hits[k].append((idx,distance,(x,y),'O' if k==side else 'U'))
    (p,q),(a,b) = [([u[2] for u in sorted(h)], ''.join(u[3] for u in sorted(h))) for h in hits]
    assert p==a and set(over)==set(p)
    code = {9:('OUOUO','UOUOU'),7:('UOU','OUO')}
    assert (q,b)==code[n]
    actual = [(int(x),F(scale[y],4)) for x,y in p]
    assert actual == {9:[(5,3),(3,4),(6,7),(6,F(29,4)),(10,F(29,4))],
                      7:[(2,2),(4,3),(8,F(21,4))]}[n]
    labels = {int(i):coordinates(x)[0] for x,i in
              re.findall(r'at (\([\d.]+,[\d.]+\)) \{\$x_(\d)\$\}',panel)}
    assert labels==dict(enumerate(p[-(3 if n==9 else 2):],1))
    d_labels = [(name, coordinates(pos)[0]) for pos, name in
                re.findall(r'at (\([\d.]+,[\d.]+\)) \{\$(D_\d\'?)\$\}', panel)]
    assert d_labels == [
        ('D_1', dotted[1]),
        ('D_2', dotted[3]),
        ("D_1'", paths[0][-4]),
        ("D_2'", paths[1][-3]),
    ]
    print(f'L_{n}: {actual}, {q}/{b}, 4 orientation arrows, bridges and x/D label coordinates OK')
    return actual,q,b


def orders(left,right):
    def fields(panel, variables):
        values = re.search(r'\\foreach '+re.escape(variables)+r' in \{([^}]+)\}',panel)[1]
        return [v.strip().split('/') for v in values.split(',')]
    entries = fields(left, r'\j/\v/\kind')
    assert [int(t[0]) for t in entries]==list(range(11))
    p = tuple(int(v) for i,v,k in entries)
    assert [int(i) for i,v,k in entries if k=='base']==[9]
    old = (0,2,4,1,5,8,6,3,7)
    assert all(abs(u-v) not in (1,8) for u,v in zip(old,old[1:]+old[:1]))
    raised = tuple(x+2 if x>=4 else x for x in old)
    assert p==raised[:3]+(5,4)+raised[3:]
    for m in (4,5):
        assert abs(p.index(m)-p.index(m+1))==1
        assert tuple(x-2 if x>m+1 else x for x in p if x not in (m,m+1))==old
    for data,w,offset in ((left,p,3),(right,range(11),5)):
        assert {name:w[int(i)] for i,name in fields(data,r'\j/\name')}=={'a':5,'b':4,'c':6}
        assert data.count('90+('+str(offset)+r'-\j)*360/11')==4
        assert 'start angle=120,end angle=60' in data
    assert r'\foreach \j in {0,...,10}' in right
    arcs={int(j):k for j,k in fields(left,r'\j/\kind')}
    assert set(arcs)=={(10+2*i)%11 for i in range(5)}
    assert {i for i,k in arcs.items() if k=='marked'}=={1,5}
    assert p[1:7]==(2,6,5,4,1,7) and p[9]==3
    bands=[(k,tuple((int(j)+i)%11 for i in range(int(d)+1))) for j,d,k in
           fields(right,r'\j/\steps/\kind')]
    assert bands==[('marked',(1,2)),('marked',(6,7)),('interval',(3,4,5)),('interval',(8,9,10,0))]
    assert all((3<=p[j]<=5)==(3<=p[(j+1)%11]<=5) for j in arcs)
    print('Two circles: P_9, bases and blocks, forced (5,4), both deletions OK')


def pictures(text):
    figs=re.findall(r'\\begin\{tikzpicture\}(.*?)\\end\{tikzpicture\}',text,re.S)
    assert len(figs)==2
    assert r'gap/.style={solid,preaction={draw=white,solid,' in figs[1]
    assert re.search(r'flow/\.style=\{[^}]*,-latex\}',figs[1])
    l,r = figs[0].split(r'\begin{scope}')[1:]
    orders(l,r)
    a,b,c = figs[1].split(r'\begin{scope}')[1:]
    actual,q,b9 = projection(a,9)
    projection(b,7)
    assert draw(c,'densely dashed,thick')==[[(4,1),(4,0),(0,0),(0,3),(4,3)]]
    assert draw(c,'thick')==[[(4,1),(4,3),(8,3)]]
    print('Top fold: both endpoints and fixed tail OK')
    return figs,actual,q,b9


if __name__=='__main__':
    versions=[]
    for language in (Path('paper'),Path('paper/zh')):
        print(language)
        main = (language/'main.tex').read_text()
        supp = (language/'supplement.tex').read_text()
        figs,actual,q,b = pictures(main)
        versions.append(figs)
        assert re.findall(r'\\label\{fig:(\w+)\}',main)==['orders','returns']
        assert r'(0,2,4,1,5,8,6,3,7)' in main
        assert r'\(P_9\)' in main and r'{$P_9$}' in main
        assert re.search(r'(Figure~|正文图 )2\(a\)',supp)
        row = re.search(r'\(x,y\)&([^\n]+)',supp)[1]
        s5 = [(int(x),F(y)) for x,y in re.findall(r'\((\d+),([\d/]+)\)',row)]
        assert actual==s5
        assert ('AD_1&'+'&'.join(q)) in supp and ('BD_2&'+'&'.join(b)) in supp
        assert r'\(x_1,x_2,x_3\)' in supp and r'\(3,4,5\)' in supp
    assert versions[0]==versions[1]
    print('Both editions use identical coordinates and agree with S3.')
