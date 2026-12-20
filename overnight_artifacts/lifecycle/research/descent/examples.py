"""Reconstruct the manual table and disprove uniqueness for the whole layer."""
from pathlib import Path
from runpy import run_path
import json
if not __debug__:
    raise SystemExit('Assertions required.')

here=Path(__file__).resolve().parent
base=here.parents[1]/'logs'/'descent'/'distance2'
routine=run_path(str(here/'maximal.py'))
apply,unit,search,edges=[routine[f] for f in ('apply','unit','search','edges')]
cross=run_path(str(here.parent/'exchanges'/'literal.py'))
rows=(base/'words.tsv').read_text().splitlines()
example=json.loads((base/'maximal.json').read_text())[-1]


def show(p):
    return ''.join(format(x,'X') for x in p)


def edge(p,i):
    return frozenset((p[i%15],p[(i+1)%15]))


def options(p):
    assert len(p)==15
    reading={edge(p,i) for i in range(15)}
    # Independent short-interval enumeration: a=0,...,5.
    possible={}
    for a in range(6):
        for x in range(15):
            required=[frozenset((x,(x+a+3)%15)),frozenset(((x+1)%15,(x+a+2)%15))]
            if not set(required)<=reading:continue
            pairs=[]
            inside={(x+j)%15 for j in range(2,a+2)}
            for b in range(15):
                match={edge(p,b+j) for j in range(1,15,2)}
                if not set(required)<=match:continue
                if any(len(inside & e)==1 for e in match):continue
                pairs.append(b)
            possible[x,a]=pairs
    return possible


def first():
    p=tuple(example['starting_word'])
    assert list(map(int,rows[2526].split()))==[15,7,*p]
    moves=example['steps_b_c_w']
    assert search(p)[0]==[1]*8 and len(moves)==7
    forward=[(14,4),(6,4),(7,4),(14,4),(0,4),(7,4),(9,1)]
    bases=[[9,11,13],[0,2],[5,7,9],[0,11,13],[3,5],[7,9,11],[3]]
    blocked=[[8],[1,8],[1],[1,8],[8],[1,8],[1]]
    prior=None
    table=[]
    for j,((x,a),step) in enumerate(zip(forward,moves,strict=True)):
        assert not unit(p)
        opts=options(p)
        actual={k for k,v in opts.items() if v}
        assert actual==({(x,a)} if j==0 else {(x,a),forward[j-1]})
        rejected={(u,1) for u in blocked[j]}
        if j==0:rejected.add((9,2))  # both outer edges exist, inside would be a unit
        assert {k for k,v in opts.items() if not v}==rejected
        for u in blocked[j]:
            b=p.index(u+2)
            assert b=={8:12,1:8}[u]
            missing=frozenset((u+1,u+3))
            assert missing==edge(p,{8:3,1:1}[u])
            pairings={edge(p,b+k) for k in range(1,15,2)}
            assert missing not in pairings
        assert opts[x,a]==bases[j]
        q=apply(p,step)
        for b in bases[j]:
            assert apply(p,(b,x,a+2))==q
        assert {z for z,_ in edges(p)}==({q,prior} if j else {q})
        assert cross['literal'](p)[1]=={tuple(sorted((u,(u+l+2)%15))):set(v)
                                          for (u,l),v in opts.items() if v}
        table.append((j,show(p),x,a,bases[j],blocked[j]))
        print(*table[-1])
        prior,p=p,q
    assert list(p)==example['before_deletion'] and unit(p)==[(3,10)]
    assert search(tuple([0,5,1,3,7,12,8,10,13,6,14,2,4,11,9]))[0]==[1,2,1,1,1,1,1]
    print(7,show(p),unit(p))
    return table,show(p)


def second():
    n,d,*word=map(int,rows[2529].split())
    p=tuple(word)
    assert n==15 and d==7 and len(search(p)[1])==7
    actions=dict(U=(7,9,3),V=(7,8,5),W=(8,14,3),Z=(8,13,5),T=(9,3,3))
    paths=[]
    for code in ('UVUWZWT','VUVWZWT'):
        path=[p]
        for letter in code:
            q=path[-1]
            assert not unit(q)
            path.append(apply(q,actions[letter]))
        assert unit(path[-1]) and (2,7) in unit(path[-1])
        assert path[3]==(0,2,6,8,14,3,7,11,1,5,10,12,9,13,4)
        assert path[-1]==(13,3,7,8,14,4,6,11,1,5,10,12,9,0,2)
        paths.append(path)
        print(code,' '.join(map(show,path)))
    assert paths[0][1]!=paths[1][1] and paths[0][2]!=paths[1][2]
    assert paths[0][3:]==paths[1][3:]
    return show(p),actions


if __name__=='__main__':
    first()
    second()
    print('[OK] Unique shortest word path for the first example only. The second has at least two.')
