"""Theorem 1.5. Read the Section 4 certificates in the two editions and in Lean.
Keep both cuts. Independently replay the moves on the entire ambient word,
including the old traversal seam, and compare actual isolated matchings
with the run test. The general statement is proved in ShieldTheorem.lean.
"""
from ast import literal_eval
from itertools import combinations, groupby, permutations
from pathlib import Path
from random import Random
import re
from runpy import run_path

if not __debug__:
    raise SystemExit('Please enable assertions.')
adj = run_path(str(Path(__file__).with_name('verify_overnight_chords.py')))
reader = adj['reader']
source = Path('lean/HardPetalProofs/ShieldCertificates.lean')
sizes = (9, 11, 13, 15)
short_source = source.with_name('TriplePaths.lean')
positions = [(2,0), (0,2,6), (14,14), (16,12)]
legacy_positions = [(0,2), (0,2,6), (0,14,14), (0,16,12)]
ends = [(6,4), (4,4), (8,6), (6,4)]
closed = [3,5,3,3]
rng = Random(155004)


def read_tex(path):
    data = Path(path).read_text()
    blocks = data.split(r'\smallskip\noindent')[1:]
    assert len(blocks) == 4, len(blocks)
    result = {}
    for k, (n, body) in enumerate(zip(sizes,blocks)):
        lines = body.split('\n\n',1)[0]
        name, *ops = re.findall(r'\\\(([^$]*?)\\\)', lines)
        assert name.startswith(r'G_{'+str(n)+'}=')
        p = literal_eval(name.split('=')[1])
        assert len(p)==n and sorted(p)==list(range(n))
        assert len(ops)==[10,12,12,13][k]
        assert all(re.fullmatch(r'I\^\{[+-]\}_\{\d+,\d+\}|X_\{\d+,\d+,\d+\}|D_\{\d+\}',s)
                   for s in ops)
        result[n] = p,[re.sub(r'[\^_{}]','',s) for s in ops]
    notes = blocks[-1].split('\n\n',1)[1].split(r'\section{')[0]
    lists = re.findall(r'\\\((\(\d+,\d+.*?\))\\\)',notes)
    assert lists == [','.join(str(x).replace(' ','') for x in seq) for seq in (ends,positions)]
    anchors = (('if it exceeds the omitted one',r'basepoint \emph{positions}') if 'zh' not in str(path)
               else ('大于所去项','各次交换的基点'))
    assert notes.replace('\n',' ').index(anchors[0]) < notes.index(lists[0]) < notes.index(anchors[1]) < notes.index(lists[1])
    return result


def read_lean(legacy=False):
    """The length-d block G_d is the constant HardPetal.Shield.Wd."""
    data = source.read_text()
    operations = data if legacy else short_source.read_text()
    which = 'path' if legacy else 'short'
    result = {}
    for n in sizes:
        p = tuple(literal_eval(re.search(rf'def W{n} : Word := (\[.*?\])',data)[1]))
        block = re.search(rf'def {which}{n} : List Op :=\s*\[(.*?)\]',operations,re.S)[1]
        ops=[]
        for token in block.split(','):
            k,*args=token.strip().split()
            if k=='.I':
                direction=args.pop()
                assert direction in ('false','true')
                k='.I'+('+' if direction=='false' else '-')
            assert k in ('.I+','.I-','.X','.D')
            ops.append(k[1:]+','.join(args))
        result[n]=p,ops
    return result


def bad(p):
    if len(p)==1:
        return set()
    return set(adj['by_runs'](p))


def direct(p):
    # Each base is tested without a height cut.
    return {(a,b) for a,b,_ in adj['isolate'](p)}


def count(s):
    return sum(len(list(g))%2 for _,g in groupby(s))


def edge_counts(p):
    for i in range(len(p)):
        x,y,*rest = p[i:]+p[:i]
        yield count((t-x)%len(p) < (y-x)%len(p) for t in rest)


def check_blocks(records,legacy=False):
    g = reader['G']
    assert records[9][0] == tuple((x-2)%9 for x in reader['cut'](g,6))
    for i,(n,(w,ops)) in enumerate(records.items()):
        e = tuple(count(t<u[0] for t in u[1:]) for u in (w,w[::-1]))
        assert e == ends[i] and min(e)>=4
        runs = tuple(edge_counts(w))
        assert runs[-1]==closed[i] and min(runs)==3
        assert not direct(w) and not bad(w)
        assert not any(reader['exchanges'](w))
        assert [j for j,s in enumerate(ops) if s.startswith('I')]==[0,1]
        # The old controls allow a string of exchanges in a single composite.
        # Only the printed paths are tested against the one-exchange rule.
        kinds=''.join(s[0] for s in ops)
        assert re.fullmatch('IIX{1,2}D[XD]*',kinds)
        if legacy:
            assert len(ops)==[10,12,13,14][i]
        else:
            assert re.fullmatch('IIXD[XD]*',kinds)
        # Under the respective rules, hide only the vertices after the
        # second I through the X (through the last X for the old controls).
        visible=[n,n+2]+[n+2-2*kinds[kinds.index('D')+1:j+1].count('D')
                           for j in range(kinds.index('D'),len(kinds))]
        assert max(visible)==n+2 and visible[-1]==1
        print('block',n,'end tests',e,'cyclic tests',runs,'moves',len(ops))
    if legacy:
        assert sum(len(v[1]) for v in records.values())==49
    else:
        assert sum(len(v[1]) for v in records.values())==47


def records():
    en=read_tex('paper/main.tex')
    zh=read_tex('paper/zh/main.tex')
    assert en == zh, 'different printed block data'
    assert en == read_lean(), 'mismatch between print and kernel witnesses'
    check_blocks(en)
    old=read_lean(legacy=True)
    assert all(old[d][0]==en[d][0] for d in sizes)
    check_blocks(old,legacy=True)
    for d,(w,ops) in old.items():
        for p in ((0,),(2,0,1)):
            for z in p:
                restore(p,z,w,ops,d,legacy=True)
    return en


def substitute(p,z,w):
    """Replace the entry z by the literal list w on the interval starting at z."""
    i=p.index(z)
    move=lambda x:x+(len(w)-1)*(x>z)
    return tuple(map(move,p[:i]))+tuple(x+z for x in w)+tuple(map(move,p[i+1:]))


def restore(p,z,w,ops,expected,legacy=False):
    """p is the word before substitution. Preserve the location of its cut."""
    j=p.index(z)
    ambient=substitute(p,z,w)
    peak=len(ambient)
    bases=[]
    first=None
    ins=0
    for instruction,op in enumerate(ops,1):
        args=tuple(map(int,re.findall(r'\d+',op)))
        if op[0]=='D':
            a,=args
            assert abs(w.index(a)-w.index(a+1))==1, 'seam deletion'
            w=tuple(x-2*(x>a) for x in w if x not in (a,a+1))
            letter='D'+str(z+a)
        elif op[0]=='I':
            i,m=args
            assert 0<=i<=len(w) and 0<=m<=len(w)
            ins+=1
            u=tuple(x+2*(x>=m) for x in w)
            w=u[:i]+((m,m+1) if op[1]=='+' else (m+1,m))+u[i:]
            letter=op[:2]+str(j+i)+','+str(z+m)
        else:
            h,m,v=args
            b=w.index(h)
            bases.append(b)
            assert b%2==0 and (len(w)-1-b)%2==0, 'exchange splits the exterior'
            assert 0<=m<m+2<=v<len(w)-1
            # Independent interval test on consecutive pairs of the two flanks.
            pairs={tuple(sorted(x)) for q in [w[:b],w[b+1:]] for x in zip(q[::2],q[1::2])}
            assert {(m,v+1),(m+1,v)}<=pairs
            assert all((m+1<x<v)==(m+1<y<v) for x,y in pairs)
            w=tuple({m:m+1,m+1:m,v:v+1,v+1:v}.get(x,x) for x in w)
            letter='X'+','.join(str(z+x) for x in args)
        after=substitute(p,z,w)
        assert reader['move'](ambient,letter)==reader['cut'](after), (p,z,op)
        peak=max(peak,len(after))
        if first is None and len(after)<len(p)+expected-1:
            first=(ins,peak)
            if not legacy:
                assert instruction==7 and op==['D6','D5','D5','D13'][sizes.index(expected)]
        ambient=after
    assert w==(0,) and ambient==p
    if legacy:
        assert tuple(bases)==legacy_positions[sizes.index(expected)]
    else:
        assert tuple(bases)==positions[sizes.index(expected)]
    assert ins==2 and first==(2,peak) and peak==len(p)+expected+3
    return peak


def selections(p):
    """A minimum nonempty cover of the bad edges, for small words only."""
    edges=bad(p)
    for k in range(1,len(p)+1):
        for s in combinations(p,k):
            if all(x in s or y in s for x,y in edges):
                return s
    raise AssertionError(p)


def construct(p, cover, slack, blocks, direct_check):
    assert len(p)%2 and sorted(p)==list(range(len(p)))
    assert cover and all(x in p for x in cover) and slack>=0 and slack%2==0
    goals=bad(p)
    assert all(x in cover or y in cover for x,y in goals)
    steps=cover
    extra=(0,)*(slack//8)
    N=len(p)+8*len(cover)+slack
    q=p
    trace=[]
    for i in range(len(steps)+len(extra)):
        z=steps[0]
        d=9+(slack%8 if not i else 0)
        tile,ops=blocks[d]
        trace.append((q,z,d))
        q=substitute(q,z,tile)
        assert sorted(q)==list(range(len(q)))
        shift=lambda x:x+(d-1)*(x>=z)
        steps=tuple(map(shift,steps[1:]))
        if not i:
            steps+=extra
        goals={(shift(x),shift(y)) for x,y in goals if z not in (x,y)}
        if direct_check:
            assert goals==bad(q)==direct(q)
    assert len(q)==N and not goals and not bad(q)
    if N<=110:
        assert not direct(q)
    peak=0
    compressed_peak=N
    for i,(r,z,d) in enumerate(reversed(trace)):
        tile,ops=blocks[d]
        assert q==substitute(r,z,tile)
        local=restore(r,z,tile,ops,d)
        assert ''.join(s[0] for s in ops[:4])=='IIXD' and all(s[0] in 'XD' for s in ops[4:])
        if i:
            assert len(q)<=N-8
        compressed_peak=max(compressed_peak,local if i else len(q)+2)
        peak=max(peak,local)
        q=r
    assert q==p and peak==N+4
    assert compressed_peak==N+2
    return len(trace)


def boundaries(blocks):
    # A vertex cover refers to traversal positions, not to heights.
    p=(1,3,2,0,4)
    assert (1,3) in bad(p)==direct(p)
    for z in (4,2,0):
        p=substitute(p,z,blocks[9][0])
    assert (9,19) in bad(p)==direct(p)
    # A cyclic recut of the inside list may spoil its interfaces.
    H=(6,8,1,4,0,5,3,7,2)
    assert H==tuple((x+6)%9 for x in reader['G'])
    assert min(edge_counts(H))==3
    assert [count(y<w[0] for y in w[1:]) for w in (H,H[::-1])]==[4,4]
    bad_cut=substitute((0,1,2),1,reader['cut'](H))
    assert bad_cut==(0,1,6,4,8,3,7,9,2,5,10)
    assert (0,1) in bad(bad_cut)==direct(bad_cut)
    # The run conditions alone do not preserve knot type. The translated
    # figure-eight word also satisfies the tests.
    f=tuple((x+2)%9 for x in reader['F'])
    assert min(edge_counts(f))==3 and not direct(f)
    assert [count(y<w[0] for y in w[1:]) for w in (f,f[::-1])]==[4,4]
    print('Negative examples: even heights, wrong inside cut, translated figure-eight.')


def test():
    blocks=records()
    boundaries(blocks)
    expected={1:{1:1},3:{2:2},5:{3:12,2:10,1:2},7:{4:116,3:462,1:128,2:14}}
    paths=0
    for n in (1,3,5,7):
        covers={}
        paths0=paths
        for r in permutations(range(1,n)):
            p=(0,)+r
            assert bad(p)==direct(p)
            cover=selections(p)
            assert 1<=len(cover)<=(n+1)//2
            covers[len(cover)]=covers.get(len(cover),0)+1
            for delta in (0,2,4,6):
                paths+=construct(p,cover,delta,blocks,n<=5)
                paths+=construct(p,p[::2],delta,blocks,n<=5)
        assert covers==expected[n]
        assert paths-paths0=={1:8,3:32,5:520,7:19544}[n]
        print('all cyclic inputs',n,'minimum positive cover histogram',covers,
              'restored blocks',paths-paths0,flush=True)
    assert paths==20104
    print('small-word total',paths)
    larger=0
    tested=set()
    for n in range(1,42,2):
        for extra in range(0,32,2):
            tested.add((n,extra))
            p=tuple(rng.sample(range(n),n))
            larger+=construct(p,p[::2],extra,blocks,n<=5)
    assert len(tested)==336
    assert tested=={(2*i+1,2*j) for i in range(21) for j in range(16)}
    assert larger==4200
    print('all 21 odd lengths through 41, 16 offsets each, restored blocks',larger)
    print('[OK] Four fixed-cut paths in both editions agree with Lean and ambient replay.')


if __name__=='__main__':
    test()
