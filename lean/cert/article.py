"""Match the printed records in both editions to the Lean data.

No TeX engine or external Python package is needed. These checks compare
the typeset inputs. The proofs of the moves and bounds reside in Lean.
"""
from pathlib import Path
import re
from itertools import groupby
import sys

LEAN = Path(__file__).resolve().parent.parent
PAPER = LEAN.parent/'paper'


def ensure(valid, problem):
    if not valid:
        raise ValueError(str(problem))


def op(t):
    if t == 'R':
        return '.R'
    x = re.fullmatch(r'I\^\{([+-])\}_\{(\d+),(\d+)\}', t)
    if x:
        return f'.I {x[2]} {x[3]} ' + ('false' if x[1] == '+' else 'true')
    ensure(re.fullmatch(r'X_\{\d+,\d+,\d+\}|D_\{\d+\}', t), t)
    return '.'+t[0]+' '+t[3:-1].replace(',', ' ')


def words(s):
    items = re.findall(r'\\\((.*?)\\\)', s, re.S)
    ensure(items, s[:100])
    ensure(s.count(r'\(')==s.count(r'\)')==len(items), 'unbalanced display')
    ensure('\x00' not in s, 'malformed display')
    return items


def paths(content):
    starts = {r'\gamma': 'gammaWord', 'f': 'FigureEight.f', 'a': 'adams11Word'}
    starts.update({f'L_{{{n}}}': f'(linearWord {n//2})' for n in range(7,16,2)})
    starts.update({rf'\Omega_{{{n}}}': f'(Omega.word {n})' for n in range(9,16,2)})
    data = []
    for chunk in content.split(r'\smallskip\noindent')[1:]:
        header = chunk.split('\n\n',1)[0]
        name, end, cap, *steps = words(header)
        ensure(re.fullmatch(r'\(\d+(?:,\d+)*\)', end) and cap.isdigit(), name)
        ensure(len(steps)>0, name)
        ops = list(map(op,steps))
        k = sum(z.startswith('.I') for z in ops)
        ensure(name in starts, name)
        start = starts.pop(name)
        data.append(f'  ⟨{start}, [{end[1:-1]}], {cap}, {k},\n    [' + ', '.join(ops) + ']⟩')
    ensure(not starts, starts)
    return ',\n'.join(data)


def fixed(content):
    sizes = [9,11,13,15]
    proof, = re.findall(r'\\begin\{proof\}\[[^\]]*\\ref\{thm:four\}[^\]]*\](.*?)\\end\{proof\}', content, re.S)
    blocks = proof.split(r'\smallskip\noindent')[1:]
    ensure(len(blocks)==len(sizes), 'fixed-cut paths')
    source = (LEAN/'HardPetalProofs/ShieldCertificates.lean').read_text()
    moves = (LEAN/'HardPetalProofs/TriplePaths.lean').read_text()
    for n, block in zip(sizes, blocks):
        header,*steps = words(block.split('\n\n',1)[0])
        initial = re.search(rf'def W{n} : Word := \[([\d,]+)\]',source)[1]
        seq = re.search(rf'def short{n} : List Op :=\s*\[(.*?)\]',moves,re.S)[1]
        ensure(header==f'G_{{{n}}}=({initial})', header)
        ensure([v.strip() for v in seq.split(',')]==list(map(op,steps)), header)

    # Recompute the endpoint tests and locate each exchange in the *current*
    # fixed list. Equality to the Lean paths above is checked before replay.
    def odd(bits):
        return sum(len(list(run)) % 2 for _, run in groupby(bits))
    pairs, positions = [], []
    for n, block in zip(sizes, blocks):
        header, *steps = words(block.split('\n\n',1)[0])
        w = list(map(int, header.split('=(')[1][:-1].split(',')))
        bits = [''.join('1' if v > a else '0' for v in rest)
                for a,*rest in [w, w[::-1]]]
        if n == 9:
            # The second string is printed in traversal order.
            for bit in (bits[0],bits[1][::-1]):
                ensure(proof.count(r'\('+bit+r'\)')==1, 'G9 endpoint marks')
        pairs.append(tuple(map(odd,bits)))
        where = []
        for step in steps:
            kind,*args = op(step).split()
            if kind == '.I':
                j, h = map(int,args[:2])
                inserted = [h,h+1] if args[2]=='false' else [h+1,h]
                w = [x+2 if x>=h else x for x in w]
                w[j:j] = inserted
            elif kind == '.X':
                a,l,r = map(int,args)
                where.append(w.index(a))
                change = {l:l+1,l+1:l,r:r+1,r+1:r}
                w = [change.get(x,x) for x in w]
            else:
                ensure(kind=='.D', 'fixed cuts do not admit rotation')
                h = int(args[0])
                ensure(abs(w.index(h)-w.index(h+1))==1,'deletion crosses seam')
                w = [x-2 if x>h+1 else x for x in w if x not in (h,h+1)]
        ensure(w==[0] and all(i%2==0 for i in where), 'block endpoint or parity')
        positions.append(tuple(where))
    for rows in (pairs, positions):
        items = ','.join(str(t).replace(' ','') for t in rows)
        ensure(proof.count(r'\('+items+r'\)')==1, ('block tests or basepoints',items))


def exchange_terms(content):
    """Regression guards for the argument in §5, distinct from the Lean proof."""
    proof = content.split(r'\label{thm:petaluma}',1)[1].split(r'\end{proof}',1)[0]
    compact = re.sub(r'\s+', '', proof)
    for key in (
        r'\Prob(H)+\mathbbE[(L)_3]=O(N^{-3})',
        r'\(2,2,2,2,2,2\)', r'\(1,1,2,2,1,1\)', r'\(10-12=6-8\)',
        r'\Prob(A_N\midE_0)=\Prob(A_N)+O(N^{-2})',
        r'\Prob(A_N\capB_N)=\frac{N\Prob(A_N)}{(N-2)(N-4)}-\frac{e^{-2}}{2N^2}+O(N^{-3})',
        r'\(6-4-1/2=3/2\)', r'\{0,2\},\quad\{4,2\},\quad\{1,-1\},\quad\{3,5\}',
        r'\(2,2,1,1\)', r'\(2,4,6\)', r'\mathbbE[(L+L^2)\mathbf1_H]',
        r'\Prob(A_N\setminusD_N)=6e^{-2}/N^2+O(N^{-3})'):
        ensure(compact.count(key)==1, ('Section 5 proof term',key))


def frequency(s):
    header = s.split(r'\label{tab:frequency}')[1].split(r'\toprule')[1]
    ensure(header.split(r'\midrule')[0].strip()==
           r'\(N\)&\(A_N\)&\(A_N\cap B_N\)&\(R_N\)&\(D_N\)&\(C_N\)\\', 'S4 columns')
    tab = header.split(r'\midrule')[1].split(r'\bottomrule')[0]
    rows = [r.strip().replace(',','').split('&') for r in tab.split(r'\\') if r.strip()]
    expect = [list(map(int,row)) for row in re.findall(
        r'^\s*Result (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)', (LEAN/'MedJM/FrequencyStatement.lean').read_text(),re.M)]
    ensure(len(expect)==len(rows)==5, 'S4 shape')
    for (m,*counts),row in zip(expect,rows):
        ensure([2*m+5,*counts]==list(map(int,row)), row)


def data(payload):
    return '''import PrintedRead

/- S1 paths transcribed from both editions by cert/article.py. -/
namespace HardPetal.MedJM.S1

def printed : List Line := [
'''+payload+''']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : printed.length=12 ∧ printed.all Line.matches=true := by
  decide +kernel

theorem records (z : Line) (h : z∈printed) :
    IsPetalWord z.p ∧ Record z.H z.p z.steps z.q z.H z.k ∧
    ReachableWithInsertions z.H z.k z.p z.q ∧ Space.related z.p z.q :=
  Line.reading (List.all_eq_true.mp valid.2 _ h)

end HardPetal.MedJM.S1
'''


def body(s, key):
    a = s.split(r'\label{tab:'+key+'}')
    ensure(len(a)==2,key)
    b = a[1].split(r'\bottomrule')[0].split(r'\midrule',1)[1]
    return b.replace(r'\midrule','').replace(r'\(', '').replace(r'\)','').replace('$','')


def rows(s, key):
    for line in body(s,key).split(r'\\'):
        if not line.strip():
            continue
        yield [v.strip().replace(r'\ ', '').replace(' ','') for v in line.split('&')]


def graph(s):
    def names(v):
        if v==r'\varnothing':
            return '[]'
        ensure(re.fullmatch(r'[A-G](?:,[A-G])*',v),v)
        return '[.'+v.replace(',',',.')+']'
    data = []
    for label,p,n,x,d in rows(s,'nonincreasing'):
        ensure(re.fullmatch(r'[A-G]',label) and re.fullmatch(r'\([\d,]+\)',p) and n.isdigit(),label)
        data.append(f'    (.{label},[{p[1:-1]}],{n},{names(x)},{names(d)})')
    ensure(len(data)==7,'S1 shape')
    return '''theorem nonincreasing :
    (S1.rows.map fun r => (r,r.rep,r.members.length,r.exchanges,r.deletions)) =
    [
'''+',\n'.join(data)+'''] := by
  decide +kernel
'''


def formula(t, n):
    e = t.replace(r'\bmodN',f'%({n})')
    ensure(re.fullmatch(r'[0-9ik()+%*-]+',e), t)
    return re.sub(r'(?<=\d)(?=[ik(])','*',e)


def edges(s, plus):
    branch = 'plus' if plus else 'minus'
    n = '4*k+1' if plus else '4*k-1'
    ty = 'Edges'+branch.title()
    guards = {'':'',r'0\lei\lek-4':' {i : ℕ} (h : i+4≤k)',
              r'0\lei\lek-5':' {i : ℕ} (h : i+5≤k)',
              r'k\ge4':' (h : 4≤k)','k=3':' (h : k=3)'}
    ans = [f'inductive {ty} (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where']
    for r,(j,ab,res,guard) in enumerate(rows(s,'omega-'+branch+'-edges')):
        ensure(ab[0]=='(' and ab[-1]==')', ab)
        a,b = ab[1:-1].split(',')
        vs = ' '.join('('+formula(t,n)+')' for t in [j,a,b,res])
        ensure(guard in guards, 'unrecognized bound '+guard)
        ans.append(f'  | row{r}'+guards[guard]+f' : {ty} k {vs}')
    ensure(len(ans)==(21 if plus else 17),branch)
    return '\n'.join(ans)+'\n'


def blockers(s):
    out = []
    # These ranges are specified in the lemma preceding Table 1.
    guards = ['','',' {i : ℕ} (h : i+4≤k)',' {i : ℕ} (h : i+5≤k)',' (h : 4≤k)',
              '',' {i : ℕ} (h : i+4≤k)',' {i : ℕ} (lo : 1 ≤ i) (hi : i+4≤k)']
    tab = list(rows(s,'blockers'))
    ensure(len(tab)==8,'Table 1 shape')
    for r,(n,p,t,ld,ab) in enumerate(tab):
        if r in [0,5]:
            ensure(n==('4k+1' if r==0 else '4k-1'),n)
            name = 'BlockPlus' if r==0 else 'BlockMinus'
            out.append(f'inductive {name} (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where')
        else:
            ensure(not n,n)
        vs = ' '.join('('+formula(v,'')+')' for v in ','.join([p,t,ld,ab]).split(','))
        out.append(f'  | row{r%5}'+guards[r]+f' : {name} k {vs}')
        if r==4:
            out.append('')
    return '\n'.join(out)+'\n'


def tables(s,m):
    return '''import NonincreaseTable

/- Columns of Tables 1, S1, S2 and S3 read from both editions.
The indexed ranges use addition so negative upper limits give no rows. -/
namespace HardPetal.MedJM.Columns

open FigureEight

'''+graph(s)+'\n'+edges(s,True)+'\n'+edges(s,False)+'\n'+blockers(m)+'''
end HardPetal.MedJM.Columns
'''



def projection(s):
    s = s.split(r'\begin{array}{c|c|c|c}',1)
    ensure(len(s)==2, 'S3 column table missing')
    s = r'\begin{array}{c|c|c|c}'+s[1]
    def array(signature):
        found = s.split(r'\begin{array}{'+signature+'}')
        ensure(len(found)==2,('projection array',signature))
        content = found[1].split(r'\end{array}',1)[0]
        return [r.strip('.').split('&') for r in
                re.sub(r'\s+','',content).replace(r'\hline','').split(r'\\')]

    head,*triples = array('c|c|c|c')
    ensure(head[0] in (r'\text{row}',r'\text{行}') and head[1:]==['s','n=2k','n=2k+1'],head)
    ensure([r[:2] for r in triples]==[['2s+1','2m'],['2s+1','2m+1'],
            ['2s+2','2m'],['2s+2','2m+1']], 'row order')
    def cell(t):
        ensure(re.fullmatch(r'\([0-9k+]+,[0-9k+]+,[0-9k+]+\)',t), t)
        return re.sub(r'(?<=\d)(?=k)','*',t)
    clauses = ['  ('+cell(p)+','+cell(n)+')' for _,_,p,n in triples]
    coords = array('c|ccccc')
    ensure(len(coords)==4 and coords[0]==['','1','2','3','4','5']
           and [r[0] for r in coords[1:]]==['(x,y)','AD_1','BD_2'],'visits')
    ensure(all(len(r)==6 for r in coords),'five visits')
    def role(r):
        ensure(r in ['U','O'],r)
        return 'true' if r=='O' else 'false'
    for t in coords[1][1:]:
        ensure(re.fullmatch(r'\(\d+,\d+(?:/4)?\)',t), t)
    xy = ','.join(coords[1][1:])
    roles = ','.join('('+role(a)+','+role(b)+')' for a,b in zip(coords[2][1:],coords[3][1:]))
    fragment = s.split(r'\begin{array}{c|ccccc}')[0].rsplit(r'\subsection',1)[1]
    raw = re.findall(r'\\\((?:L_9=\()?([0-9]+(?:,[0-9]+){8})\)?\\\)',fragment)
    ensure(len(raw)==2,'L9 and its columns')
    return '''import RoundingCrossing

/- S3, read from both editions. Coordinates are in the unscaled
row variable. True denotes an overpass. -/
namespace PetalProjection.Rounded

abbrev Triple := ℤ × ℤ × ℤ

def columns (k : ℤ) : List (Triple × Triple) := [
'''+',\n'.join(clauses)+''']

def word9 : List ℕ := ['''+raw[0]+''']
def columns9 : List ℤ := ['''+raw[1]+''']
noncomputable def places : List Plane := ['''+xy+''']
def roles : List (Bool × Bool) := ['''+roles+''']

end PetalProjection.Rounded
'''


def arrays(s,m):
    def read(text,kind):
        piece = text.split(r'\begin{array}{'+kind+'}')
        ensure(len(piece)==2, ('array',kind))
        blocks = piece[1].split(r'\end{array}',1)
        ensure(len(blocks)==2, ('unterminated array',kind))
        body = re.sub(r'\s+','',blocks[0]).replace(r'\hline','').replace(r'{,}','')
        return [r.rstrip('.,').split('&') for r in body.split(r'\\')]

    def nat(t):
        ensure(re.fullmatch(r'(?:0|[1-9][0-9]*)',t), ('integer',t))
        return t

    def pair(t):
        ensure(re.fullmatch(r'\(\d+,\d+\)',t), ('integer pair',t))
        return t

    def lit(items):
        return '['+','.join(items)+']'

    h,*a = read(s,'c|rrrr')
    ensure(h==['','|u|=7','|u|=9','|u|=11','|u|=13'] and len(a)==5,'layer header')
    for j,r in enumerate(a):
        ensure(r[0]==rf'u\inS_{j}' and len(r)==5, ('layer row',j))
    layers = ',\n  '.join(lit(map(nat,r[1:])) for r in a)
    h,r = read(s.split(r'\begin{array}{c|c|c|c}')[0],'c|ccccc')
    ensure(h==['k','3','4','5','6','7'] and r[0]==r'(2k+14,2k+15)\bmodN'
           and len(r)==6,'residue array')
    reduced = lit(map(pair,r[1:]))
    h,*a = read(s,'r|ccccc')
    ensure(h==['N','(u,v)','(a,b)',r'(s,\ell)','t','E_t'] and len(a)==5,'exception array')
    exceptional = ',\n  '.join('⟨'+','.join([nat(n),pair(uv),pair(ab),pair(sl),nat(t),pair(cd)])+'⟩'
                               for n,uv,ab,sl,t,cd in a)
    h,*a = read(s,'c|cc')
    ensure(h==['','N=4k+1','N=4k+3'] and len(a)==2,'row test')
    def crossings(row,x,y):
        name,plus,minus = row
        ensure(name in [x+'\\text{'+w+'}'+y for w in ('over','上穿')],('over',name))
        def cell(c):
            p = re.fullmatch(r'4m\+([234]),\\0\\lem<k(-1)?',c)
            ensure(p,('domain',c))
            return '(4*m+'+p[1]+',k'+(p[2] or '')+')'
        return '('+cell(plus)+','+cell(minus)+')'
    one = crossings(a[0],'A','B')
    two = crossings(a[1],'B','A')

    # The two geometric displays use the same scaled y-coordinate as
    # ReturnGrid. The parser admits only the symbols of the displayed chart.
    h,*a = read(s,'@{}lcll@{}')
    ensure(len(h)==4 and len(a)==5,'rectangles')
    move = [('raise','抬升'),('moveright','右移'),('shiftonearm','移臂'),
            ('bottomarm','下臂'),('topfold','顶部折回')]
    fields = {'a_i':'l.a','b_i':'l.b','o_i':'l.o','X_i':'l.X',
              'u_i':'l.u','h_i':'l.h','o_2':'l.p','X_2':'l.Y','h_2':'l.g',
              'N-1':'l.top','k':'k','3k':'(3*k)','0':'0','1':'1','3':'3'}
    def pair2(t):
        ensure(t[0]+t[-1] in ['()','[]'],t)
        x,y = t[1:-1].split(',')
        ensure(x in fields and y in fields,t)
        return '('+fields[x]+','+fields[y]+')'
    def region(t):
        u = {'I_i':'(l.a,l.b)','J_i':'(l.o,l.X)','K_i':'(l.u,l.shift)','J_2':'(l.p,l.Y)'}
        if t in u:
            return u[t]
        ensure(t.startswith('['),t)
        return pair2(t)
    frames=[]
    for j,(name,plane,rect,tips) in enumerate(a):
        ensure(name in [r'\text{'+w+'}'+('(4k+1)' if j==4 else '') for w in move[j]],name)
        coord,value=plane.split('=')
        ensure(coord in ['x','y','z'] and value in fields,plane)
        u,v = rect.split(r'\times')
        p,q = tips.split(',\\')
        ensure(p.startswith('(') and q.startswith('('),tips)
        frames.append(f'  | .{["raiseBar","moveRight","shift","floor","top"][j]} => '+
            'box .'+coord+' '+fields[value]+' '+region(u)+' '+region(v)+' '+pair2(p)+' '+pair2(q))
    t = read(s,r'@{}l@{\quad}l@{}')
    ensure(len(t)==2 and all(len(r)==2 for r in t),'ascending edges')
    def endpoint(s):
        result=re.fullmatch(r'\((c_j|c_\{j\+1\}|c_\{n\+j\}|c_\{n\+j\+1\}),(8j(?:\+(?:4|8|12))?)\)',s)
        ensure(result,s)
        tag=result[1][2:].strip('{}')
        return '(col n ('+tag+'),'+result[2].replace('8j','8*j')+')'
    def ascending(s):
        x,y = s.rstrip(',').split(r'\longrightarrow')
        return '('+endpoint(x)+','+endpoint(y)+')'
    edges = ',\n  '.join(ascending(c) for r in t for c in r)
    return '''import ArrayTypes

/- Unnumbered arrays of Sections S1–S3 in both editions.
Table row heights in the rectangles are stored in quarter rows. -/
namespace HardPetal.MedJM.Display
open ReturnGrid

def layerRows : List (List ℕ) := [
  '''+layers+''']

def residues : List (ℕ × ℕ) := '''+reduced+'''

def exceptions : List ExceptionRow := [
  '''+exceptional+''']

def gridRows (k m : ℤ) := ('''+one+''',
  '''+two+''')

def frame (k : ℤ) (l : Parameters) : Action → Frame
'''+ '\n'.join(frames)+'''

def ascending (n j : ℤ) := [
  '''+edges+''']

end HardPetal.MedJM.Display
'''

def main():
    a,b = [p.read_text() for p in [PAPER/'supplement.tex',PAPER/'zh/supplement.tex']]
    grid = projection(a)
    ensure(grid==projection(b), 'projection displays differ between editions')
    if sys.argv[1:]==['--projection']:
        print(grid, end='')
        return
    ensure(grid==(LEAN/'MedJM/RoundingRows.lean').read_text(), 'S3 projection mismatch')
    x = paths(a)
    ensure(x==paths(b), 'paths differ between the supplements')
    for f in [a,b]:
        frequency(f)
    m,n = [p.read_text() for p in [PAPER/'main.tex',PAPER/'zh/main.tex']]
    for f in [m,n]:
        fixed(f)
        exchange_terms(f)
    display = arrays(a,m)
    ensure(display==arrays(b,n),'unnumbered arrays differ between editions')
    if sys.argv[1:]==['--arrays']:
        print(display, end='')
        return
    ensure(display==(LEAN/'MedJM/ArrayInput.lean').read_text(),'unnumbered array mismatch')
    tab = tables(a,m)
    ensure(tab==tables(b,n),'tables differ between the editions')
    if sys.argv[1:]==['--tables']:
        print(tab, end='')
        return
    code = data(x)
    if sys.argv[1:]==['--emit']:
        print(code, end='')
        return
    ensure(not sys.argv[1:], sys.argv[1:])
    ensure(tab==(LEAN/'MedJM/PrintedTables.lean').read_text(),'S1-S3 or Table 1 mismatch')
    ensure(code==(LEAN/'MedJM/PrintedData.lean').read_text(), 'S1 Lean record mismatch')
    print('EN/ZH and Lean agree on the 12 cyclic paths, 4 fixed-cut paths, all five numbered tables and all eight arrays in S1-S3. Section 5 proof quantities checked separately.')


if __name__=='__main__':
    main()
