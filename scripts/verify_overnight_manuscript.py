"""Replay the printed moves and evaluate the edge tables in both editions, from the repository root."""
from ast import literal_eval
from collections import Counter
from itertools import chain, permutations, product
from pathlib import Path
import re

if not __debug__:
    raise SystemExit('Please enable assertions.')


def cut(p, x=0):
    j = p.index(x)
    return p[j:] + p[:j]


def orbit(p):
    n = len(p)
    return {cut(tuple((x + r) % n for x in u))
            for u in (p, tuple(-x for x in reversed(p))) for r in range(n)}


def edges(p):
    return list(zip(p, p[1:] + p[:1]))


def exchanges(p):
    for h in p:
        t = cut(p, h)
        mate = {}
        for a, b in zip(t[1::2], t[2::2]):
            mate[a], mate[b] = b, a
        for m, v in mate.items():
            if v >= m+3 and mate.get(m+1) == v-1:
                gap = range(m+2, v-1)
                if all(mate[x] in gap for x in gap if x != h):
                    yield h, m, v-1


def move(p, op):
    n = len(p)
    args = [int(x) for x in re.findall(r'\d+', op)]
    if op[0] == 'I':
        j, m = args
        assert j <= n and m <= n
        old = tuple(x if x < m else x+2 for x in p)
        a = (m, m+1)
        q = old[:j] + (a if '+' in op else a[::-1]) + old[j:]
    elif op[0] == 'D':
        m, = args
        assert abs(p.index(m) - p.index(m+1)) in (1, n-1)
        q = tuple(x if x < m else x-2 for x in p if x not in (m, m+1))
    elif op[0] == 'X':
        h, m, w = args
        assert (h, m, w) in exchanges(p), (p, op)
        swap = {m:m+1, m+1:m, w:w+1, w+1:w}
        q = tuple(swap.get(x, x) for x in p)
    elif op == 'R':
        q = tuple((x+1) % n for x in p)
    else:
        assert op == 'S'
        q = tuple(n-1-x for x in reversed(p))
    assert sorted(q) == list(range(len(q))) and len(q) % 2
    return cut(q)


F = (0,4,8,1,5,7,2,6,3)
G = (0,2,4,7,3,8,6,1,5)
Q = (0,2,4,1,6,3,5)
W = (0,4,8,1,5,7,9,12,2,6,10,11,3)
EXCEPTION = {9:(0,2,5,3,8,1,7,4,6), 11:(0,9,1,7,4,6,10,2,5,3,8),
             15:(0,13,11,1,7,4,6,14,2,5,3,8,10,12,9)}


def linear(n):
    return tuple(2*j % n for j in range(n))


def omega(n):
    if n in EXCEPTION:
        return EXCEPTION[n]
    k = (n+1)//4
    if n % 4 == 1:
        p = [x for i in range(k-3) for x in (11+2*i, 4*k-1-2*i)] + [2*k+5]
        q = [x for i in range(k-3) for x in (4*k-2*i, 10+2*i)] + [2*k+4]
        r = [2*k+6, 9]
    else:
        p = [x for i in range(k-3) for x in (2*k+4-2*i, 2*k+6+2*i)] + [10]
        q = [2*k+5]
        r = [2*k+3] + [x for i in range(k-4) for x in (2*k+1-2*i, 2*k+7+2*i)] + [9]
    return (0, *p, 1,7,4,6, *q, 2,5,3,8, *r)


def paths(main, s):
    v = (0,7,3,5,1,6,8,2,4)
    x = move(v, 'X8,0,6')
    for word in (F, G, Q, v, x):
        assert str(word).replace(' ', '') in main
    assert move(x, 'D7') == Q
    old = linear(5)
    inserted = move(old, 'I+0,0')
    shifted = cut(tuple((a-1) % 7 for a in inserted), 1)
    assert shifted == (1,3,5,2,4,6,0) and move(shifted, 'D0') == old
    for word in (inserted, shifted, cut(old,1)):
        assert str(word).replace(' ', '') in s
    starts = {r'\gamma': G, 'f': F, 'a': (0,8,2,4,6,9,1,3,7,10,5)}
    starts.update({f'L_{{{n}}}': linear(n) for n in range(7,16,2)})
    starts.update({rf'\Omega_{{{n}}}': omega(n) for n in (9,11,13,15)})
    for block in re.findall(r'\\smallskip\\noindent(.*?)(?=\n\n)', s, re.S):
        name, end, cap, *steps = re.findall(r'\\\((.*?)\\\)', block)
        assert re.fullmatch(r'\([0-9]+(?:,[0-9]+)*\)',end) and re.fullmatch(r'[0-9]+',cap)
        assert steps and all(re.fullmatch(
            r'I\^\{[+-]\}_\{[0-9]+,[0-9]+\}|X_\{[0-9]+,[0-9]+,[0-9]+\}|D_\{[0-9]+\}|[RS]', op)
            for op in steps), ('bad printed instruction',name,steps)
        p = starts.pop(name)
        peak = len(p)
        for j, op in enumerate(steps):
            p = move(p, op)
            peak = max(peak, len(p))
            if j < 2 and name in ('f', r'\gamma'):
                label = ('f_1', 'w')[j] if name == 'f' else rf'\gamma_{j+1}'
                assert label + '&=' + str(p).replace(' ', '') in s
            if j == 1 and name == 'f':
                assert p == W
        assert p == tuple(map(int, end[1:-1].split(','))) and peak == int(cap), name
        print(name, len(steps), 'moves, peak', peak, 'endpoint', p)
    assert not starts
    shifts = {int(i):literal_eval(p) for i, p in re.findall(r'q_(\d)&=(\([\d,]+\))', s)}
    assert set(shifts) == set(range(7)) and set(shifts.values()) == orbit(Q)
    assert all(move(shifts[i], 'R') == shifts[(i+1)%7] for i in shifts)
    assert move(Q, 'S') == shifts[6]
    p = Q
    for op in ('I-0,0','R','S','X6,4,7','D3'):
        p = move(p, op)
        if op in ('S','X6,4,7','D3'):
            assert str(p).replace(' ', '') in s
    assert p == (0,2,5,3,1,6,4) and not orbit(p) & orbit(Q)


def insertion_counts():
    for start, size, new in [(F,1458,126), (G,2916,252)]:
        base = orbit(start)
        direct = {move(p,f'I{sign}{j},{m}') for p,j,m,sign in product(base,range(9),range(10),'+-')}
        closed = set().union(*(orbit(p) for p in direct))
        assert len(direct) == size and len(closed-direct) == new
        assert all(not list(exchanges(p)) for p in closed | base)
        outputs = {move(p,f'D{min(a,b)}') for p in closed for a,b in edges(p) if abs(a-b)==1}
        assert outputs == base
        for p in closed:
            assert (p in direct) == any(abs(a-b)==1 for a,b in edges(p))
            assert p in direct or any(abs(a-b)==10 for a,b in edges(p))
        print(start, 'orbit', len(base), 'ordinary', size, 'extra', new, 'closed', len(closed))


def insertion_layers():
    """Work on dihedral orbits, counting each with its actual number of cyclic words."""
    matrix = []
    pending = [F]
    for i in range(5):
        seen = set()
        sources = []
        count = Counter()
        while pending:
            p = pending.pop()
            if p in seen:
                continue
            group = orbit(p)
            seen.update(group)
            n = len(p)
            count[n] += len(group)
            if n <= 11:
                sources.append(p)
            # Height rotation suffices for X and D since reflection conjugates each move.
            for r in range(n):
                q = tuple((x+r) % n for x in p)
                for h, m, w in exchanges(q):
                    pending.append(move(q, f'X{h},{m},{w}'))
                for a, b in edges(q):
                    if abs(a-b) == 1:
                        pending.append(move(q, f'D{min(a,b)}'))
        assert count.keys() <= {7, 9, 11, 13} and sum(count.values()) == len(seen)
        seven = {p for p in seen if len(p) == 7}
        expected = orbit(Q) if i >= 3 else set()
        if i == 4:
            expected |= orbit((0,2,5,3,1,6,4))
        assert seven == expected
        matrix.append([count[k] for k in (7, 9, 11, 13)])
        print(f'S_{i} at 7,9,11,13:', matrix[-1])
        if i < 4:
            # All cyclic position gaps, height gaps and orders on one representative suffice.
            for p in sources:
                n = len(p)
                for j, m, sign in product(range(n), range(n+1), '+-'):
                    pending.append(move(p, f'I{sign}{j},{m}'))
    assert matrix == [[0,9,0,0],[0,9,1584,0],[0,9,1628,240786],[7,171,2002,252902],[14,1503,45375,388492]]
    return matrix


def nonincreasing(s, counts):
    rows = {}
    for line in s.splitlines():
        if re.match(r'\s*\\\([A-G]\\\)\s*&', line):
            name, p, size, x, d = re.sub(r'\\[()]|\\varnothing|\\\\|\s', '', line).split('&')
            assert name not in rows and size.isdecimal()
            for dest in (x,d):
                assert re.fullmatch(r'(?:[A-G](?:,[A-G])*)?',dest)
                assert not dest or len(set(dest.split(',')))==len(dest.split(','))
            rows[name] = literal_eval(p), int(size), set(x)-{','}, set(d)-{','}
    labels = {u:r for r,(p,*_) in rows.items() for u in orbit(p)}
    assert labels[W]=='A' and len(rows)==7 and len(labels)==153
    for r,(p,size,x,d) in rows.items():
        assert p==min(orbit(p)) and size==len(orbit(p))
        assert {labels[move(u, f'X{h},{m},{w}')] for u in orbit(p) for h,m,w in exchanges(u)} == x
        assert {labels[move(u, f'D{min(a,b)}')] for u in orbit(p) for a,b in edges(u) if abs(a-b)==1} == d
    # Table S1 takes the union over each orbit. D need not exist at every cut.
    rep = rows['A'][0]
    rotated = cut(tuple((x-1) % len(rep) for x in rep))
    assert rotated == (0,4,8,11,1,3,5,9,2,6,10,7,12)
    assert labels[rotated] == 'A' and labels[move(rep,'D0')] == 'B'
    assert all(abs(a-b) != 1 for a,b in edges(rotated))
    assert labels[F] == 'E' and Counter(map(len, labels)) == {13:78, 11:66, 9:9}
    reached = set()
    pending = {'A'}
    while pending:
        label = pending.pop()
        reached.add(label)
        _, _, x, d = rows[label]
        pending |= (x | d) - reached
    assert reached == set(rows)
    matrix = [[int(a) for a in re.findall(r'\d+', row)] for row in
              re.findall(r'u\\in S_\d\s*&(.*)',s.replace('{,}', ''))]
    assert matrix == counts
    blocks = re.findall(r'\\begin\{array\}\{c\|rrrr\}(.*?)\\end\{array\}',s,re.S)
    assert len(blocks)==1
    head,body=blocks[0].split(r'\hline')
    assert ''.join(head.split()) == r'&|u|=7&|u|=9&|u|=11&|u|=13\\'
    strict=[]
    for i,line in enumerate(body.strip().split(r'\\')):
        label,*cells=[x.strip() for x in line.split('&')]
        assert label == rf'u\in S_{i}' and len(cells)==4
        assert all(re.fullmatch(r'(?:0|[1-9][0-9]{0,2}(?:\{,\}[0-9]{3})*)',x)
                   for x in cells), ('bad layer entry',cells)
        strict.append([int(x.replace('{,}','')) for x in cells])
    assert strict == counts and len(strict)==5 and sum(map(sum,strict))==934491
    print('S1 exact destinations, orbit sizes, printed S0..S4 matrix OK')


def candidates(p):
    n = len(p)
    positions = {frozenset(e):j for j,e in enumerate(edges(p))}
    return {(i,j) for i,(x,y) in enumerate(edges(p)) for r in (1,-1)
            if (j:=positions.get(frozenset(((x+r)%n,(y-r)%n)), -1)) > i+1 and j-i < n-1}


def check_block(p, uv, t, length, offset, starts):
    n = len(p)
    u,v = uv
    a,b = starts
    es = edges(p)
    assert set(es[u]+es[v]) == {a,(a+1)%n,b,(b+1)%n}
    s = (v+2)%n if (v-u)%2 else (u+2)%n
    assert length == ((u-s)%n if s==(v+2)%n else (v-s)%n)
    assert (t-s)%n == offset and offset%2 == 0 and offset+2 <= length
    assert sum(0 < (h-a-1)%n < (b-a-1)%n for h in es[t]) == 1
    assert sum(0 < (h-b-1)%n < (a-b-1)%n for h in es[t]) == 1
    return s


def residual(p):
    n = len(p)
    k = (n+1)//4
    u = p
    for op in (f'I+{p.index(2)+1},6','X6,4,7','D3','X5,3,6','D4','D2','D1','D1','D0'):
        u = move(u, op)
    m, d = n-10, (n-15)//2
    if n==13:
        assert u==cut((1,0,2)) and move(u,'D0')==(0,)
        return
    U = [(2*i+1, m-2-2*i) for i in range(k-4)]
    V = [(m-1-2*i, 2*i) for i in range(d-len(U))]
    if n%4==1:
        t = tuple(chain(*U, (d,d+4,d+2), *V, (d+1,d+3)))
        end = (0,4,2,1,3)
    else:
        t = tuple(chain((d+2,d+4,d), *reversed(V), (d+3,d+1), *reversed(U)))
        end = (2,4,0,3,1)
    assert cut(t)==u
    for _ in range(d):
        u = move(move(u,'R'),'D0')
    assert u == cut(end)
    for _ in range(2):
        u = move(u, 'D'+str(next(min(a,b) for a,b in edges(u) if abs(a-b)==1)))
    assert u==(0,)


def edge_tables(main, supp):
    table = [re.findall(r'\\\((.*?)\\\)', line) for line in main.splitlines()
             if line.count('&')==4 and re.match(r'\s*(?:\\\(4k[+-]1\\\))?\s*&\\\(2', line)]
    cyclic = [line.strip(' \\').replace('$','').replace(' ', '').split('&')
              for line in supp.splitlines() if line.startswith('$') and line.count('&')==3]
    assert len(table)==8 and len(cyclic)==36
    assert [row[:-4] for row in table] == [['4k+1'],[],[],[],[],['4k-1'],[],[]]
    zh = '花瓣' in main
    header = r'\(N\)&\((u,v)\)&\(t\)&\((\ell,\delta)\)&' + ('块起点' if zh else 'block starts')
    assert main.splitlines().count(header+r'\\')==1
    edges_header = ('边下标 & 有序高度 & 和（模 $N$） & 范围' if zh else
                    'Edge index & Ordered heights & Sum mod $N$ & Range')
    for branch,sign,k,count in [('plus','+',3,20),('minus','-',5,16)]:
        anchor = r'\label{tab:omega-'+branch+'-edges}'
        assert supp.count(anchor)==1
        before,after=supp.split(anchor)
        caption = before.rsplit(r'\caption{',1)[1]
        assert r'\Omega_{4k'+sign+'1}' in caption and r'$k\ge'+str(k)+'$' in caption
        box=after.split(r'\end{tabular}',1)[0].splitlines()
        assert box.count(edges_header+r'\\')==1
        assert sum(row.startswith('$') and row.count('&')==3 for row in box)==count
    for n in sorted(EXCEPTION):
        p = omega(n)
        sums = Counter(sum(e)%n for e in edges(p))
        assert sorted(x for x in sums if sums[x]>1) == {9:[2,8],11:[0,8,10],15:[7,8,9,11]}[n]
        found = set()
        for row in re.findall(rf'^\s*{n}&(\(\d+,\d+\)&.*)$', supp, re.M):
            uv, ab, (s, length), t, e = map(literal_eval, row.strip(' \\').split('&'))
            assert edges(p)[t]==e and check_block(p,uv,t,length,(t-s)%n,ab)==s
            found.add(uv)
        assert found==candidates(p)
    for n in range(13, 202, 2):
        if n==15:
            continue
        k, plus = (n+1)//4, n%4==1
        p = omega(n)
        assert sorted(p)==list(range(n)) and all(2<=abs(a-b)<=n-2 for a,b in edges(p))
        residual(p)
        def value(expr, i):
            expr = re.sub(r'(\d)(?=[ki(])',r'\1*',expr.replace(r'\bmod','%').replace('\\','').replace(' ',''))
            assert re.fullmatch(r'[\dkiN()+*,%\-]+',expr)
            return eval(expr, {'__builtins__':{}}, {'i':i,'k':k,'N':n})
        got = {}
        for idx, uv, total, guard in (cyclic[:20] if plus else cyclic[20:]):
            rng = {'':[0],r'k\ge4':[0] if k>=4 else [],'k=3':[0] if k==3 else [],
                   r'0\lei\lek-4':range(k-3),r'0\lei\lek-5':range(k-4)}[guard]
            for i in rng:
                j = value(idx,i)
                e = value(uv,i)
                assert j not in got and sum(e)%n==value(total,i)
                got[j] = e
        assert got==dict(enumerate(edges(p)))
        ranges = ([[0],[0],range(k-3),range(k-4),[0] if k>=4 else []] if plus
                  else [[0],range(k-3),range(1,k-3)])
        found = set()
        for row, rng in zip(table[:5] if plus else table[5:], ranges):
            for i in rng:
                uv, t, (length, offset), ab = [value(expr,i) for expr in row[-4:]]
                assert uv not in found
                check_block(p,uv,t,length,offset,ab)
                found.add(uv)
        assert found==candidates(p)
        if n<=23:
            print('Omega', n, 'edges', len(got), 'candidate indices', sorted(found))
    print('Tables 1, S2, S3, exceptional pairs and all reductions through N=201 OK')


def independent_census():
    for p in (EXCEPTION[9],EXCEPTION[11],EXCEPTION[15],(0,8,2,4,6,9,1,3,7,10,5)):
        assert all(1 < abs(a-b) < len(p)-1 for a,b in edges(p))
        assert not any(list(exchanges(u)) for u in orbit(p))
    print('Rigid orbits of the three exceptions and a OK')
    for n, expected in ((5,(2,2)),(7,(46,46)),(9,(3106,2530))):
        gap_free = 0
        rigid = 0
        for rest in permutations(range(1,n)):
            p = (0,)+rest
            if any(abs(a-b) in (1,n-1) for a,b in edges(p)):
                continue
            gap_free += 1
            if not any(list(exchanges(u)) for u in orbit(p)):
                rigid += 1
        assert (gap_free, rigid) == expected
        print(f'N={n}: gap-free={gap_free}, rigid={rigid}, loss={gap_free-rigid}')


if __name__ == '__main__':
    insertion_counts()
    independent_census()
    layer_counts = insertion_layers()
    for folder in (Path('paper'),Path('paper/zh')):
        print(folder)
        supplement = (folder/'supplement.tex').read_text()
        main = (folder/'main.tex').read_text()
        paths(main, supplement)
        nonincreasing(supplement, layer_counts)
        edge_tables(main, supplement)
