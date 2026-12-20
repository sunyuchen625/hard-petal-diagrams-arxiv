"""Generate standalone Lean proofs from the two agreed tables, on a fresh path.

Neither this generator nor the distance search is part of the Lean trust base.
Each theorem names a literal list of words and the claimed minimum exchange count.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import sys
if not __debug__:
    raise SystemExit('Assertions required.')

literal=run_path(str(Path(__file__).with_name('maximal.py')))
search,edges=literal['search'],literal['edges']
expected={(9,1):(396,28),(11,2):(1870,88),(13,4):(260,10),(15,7):(180,6)}


def normalize(q):
    i=q.index(0)
    return q[i:]+q[:i]


def recuts(p):
    n=len(p)
    for flip in (False,True):
        q=tuple(n-1-x for x in reversed(p)) if flip else p
        for k in range(n):
            yield normalize(tuple((x+k)%n for x in q)),k,flip


@lru_cache(maxsize=25000)
def orbit(p):
    return tuple(sorted({q for q,_,_ in recuts(p)}))


def transport(p,r):
    return next((k,f) for q,k,f in recuts(p) if q==r)


def code(p):
    return '['+','.join(map(str,p))+']'


def layer(seeds):
    return sorted({min(orbit(q)) for p in seeds for q,_ in edges(p)})


def generate(idx,r,d):
    literal_root=code(r)
    members=orbit(r)
    assert r==members[0]
    _,steps,_,(i,h),_=search(r)
    assert len(steps)==d
    tag=f'Case{idx:03d}'
    pt='['+','.join(str(s) for s in steps)+']'
    lines=['import DistanceKernel','', 'open HardPetal HardPetal.Distance',
           f'namespace {tag}', 'set_option maxHeartbeats 30000000',
           'set_option maxRecDepth 100000', '',
           f'def r : Word := {literal_root}',
           f'def steps : List (Nat × Nat × Nat) := {pt}',
           'def es : List Entry := [']
    items=[]
    for p in members:
        k,f=transport(p,r)
        items.append(f'  ({code(p)}, {k}, {str(f).lower()})')
    lines+= [',\n'.join(items)+']', 'def s0 := words es']
    # Build a graph of orbits at distance <d. Every arrow is checked over
    # *all* listed words by screen. Reuse that same proof at later depths.
    queue=[r]
    at={r:0}
    index={r:0}
    graph=[]
    for j,p in enumerate(queue):
        if j:
            lines.append(f'def s{j} : List Word := ['+',\n  '.join(map(code,orbit(p)))+']')
        adj=[]
        if at[p]+1<d:
            for z in layer([p]):
                if z not in at:
                    at[z]=at[p]+1
                    index[z]=len(queue)
                    queue.append(z)
                adj.append(index[z])
            assert adj
        graph.append(adj)
    sizes=[sum(len(orbit(p)) for p in queue if at[p]==k) for k in range(d)]
    for j,adj in enumerate(graph):
        target=' ++ '.join(f's{l}' for l in adj) if adj else '[]'
        flag=1 if adj else 0
        lines+=[f'def t{j} : List Word := {target}',
                f'theorem check{j} : screen s{j} t{j} {flag} = true := by decide +kernel']
    for k in range(1,d+1):
        for j,p in enumerate(queue):
            if at[p]+k>d:continue
            adj=graph[j]
            proof=f'(lower_zero t{j})'
            if k>1:
                proof=f'h{adj[0]}_{k-1}'
                for l in adj[1:]:
                    proof=f'(Lower.append {proof} h{l}_{k-1})'
            step='relay' if adj else 'HardPetal.Distance.raise'
            lines+=[f'theorem h{j}_{k} : Lower s{j} {k} :=',
                    f'  {step} (s := s{j}) (t := t{j}) (k := {k-1}) check{j} {proof}']
    lines+=['', f'theorem exact_distance : (words es).length = {len(members)} ∧ (words es).Nodup ∧',
            f'    ∀ p ∈ words es, p.length = {len(r)} ∧ p.head? = some 0 ∧ Exact p {d} := by',
            '  refine ⟨by decide +kernel, by decide +kernel, ?_⟩',
            f'  have hw : ∀ p ∈ words es, p.length = {len(r)} ∧ p.head? = some 0 := by decide +kernel',
            '  intro p hp',
            '  refine ⟨(hw p hp).1, (hw p hp).2, ?_⟩',
            f'  exact certify (r := r) (i := {i}) (h := {h}) (steps := steps) (es := es)',
            f'    (by decide +kernel) (by decide +kernel) h0_{d} p hp',
            f'#print axioms {tag}.exact_distance', f'end {tag}']
    return '\n'.join(lines)+'\n',sizes


def groups(source):
    raw=source.read_bytes()
    assert sha256(raw).hexdigest()=='a14ff6bb13b00ff10682a192792c76f40c614451d750dea0015bba9d36891b31'
    records={}
    for line in raw.splitlines():
        n,d,*xs=map(int,line.split())
        p=tuple(xs)
        assert p[0]==0 and sorted(xs)==list(range(n)) and p not in records
        records[p]=d
    assert Counter((len(p),d) for p,d in records.items())=={k:t[0] for k,t in expected.items()}
    roots={}
    done=set()
    for p,d in sorted(records.items(),key=lambda item:(len(item[0]),item[0])):
        if p in done:continue
        members=orbit(p)
        assert p==members[0] and not done.intersection(members)
        assert all(records[q]==d for q in members)
        done.update(members)
        roots[p]=d
    assert done==set(records)
    assert Counter((len(p),d) for p,d in roots.items())=={k:t[1] for k,t in expected.items()}
    return roots


def write(source,dest):
    roots=groups(source)
    dest.mkdir()
    manifest=[]
    index=['file\tN\td\twords\tlevels\trepresentative']
    for idx,(p,d) in enumerate(roots.items(),start=1):
        data,sizes=generate(idx,p,d)
        name=f'Case{idx:03d}.lean'
        (dest/name).write_text(data)
        manifest.append(f'{sha256(data.encode()).hexdigest()}  {name}')
        index.append('\t'.join([name,str(len(p)),str(d),str(sizes[0]),','.join(map(str,sizes)),code(p)]))
    (dest/'cases.sha256').write_text('\n'.join(manifest)+'\n')
    (dest/'cases.tsv').write_text('\n'.join(index)+'\n')
    print('Proofs generated:',len(roots),'covering',sum(len(orbit(r)) for r in roots),'words.')


if __name__=='__main__':
    assert len(sys.argv)==3
    write(Path(sys.argv[1]),Path(sys.argv[2]))
