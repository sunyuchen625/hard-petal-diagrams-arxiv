"""Read the literal starts and theorem statements without importing proofs.py."""
from collections import Counter
from pathlib import Path
import csv
import re
import sys
if not __debug__:
    raise SystemExit('Assertions required.')


def read(text):
    head='def es : List Entry := [\n'
    assert text.count(head)==1 and text.count('theorem exact_distance')==1
    block,tail=text.split(head)[1].split(']\ndef s0 := words es\n')
    group=[]
    for entry in block.split(',\n'):
        row=re.fullmatch(r'  \(\[([0-9,]+)\], ([0-9]+), (true|false)\)',entry)
        assert row
        p=tuple(map(int,row[1].split(',')))
        assert 0<=int(row[2])<len(p)
        group.append(p)
    assert group==sorted(set(group)) and group
    stmt=tail.split('theorem exact_distance : ')[1].split(' := by\n')[0]
    m=re.fullmatch(r'\(words es\).length = (\d+) ∧ \(words es\).Nodup ∧\n    '
                   r'∀ p ∈ words es, p.length = (\d+) ∧ p.head\? = some 0 ∧ Exact p (\d+)',stmt)
    assert m is not None
    size,n,d=map(int,m.groups())
    assert len(group)==size
    assert all(p[0]==0 and sorted(p)==list(range(n)) for p in group)
    return group,n,d


def audit(path,words,change=None):
    rows=[]
    imports=[]
    binds=[]
    count=Counter()
    with (path/'cases.tsv').open() as fp:
        cases=list(csv.DictReader(fp,delimiter='\t'))
    assert len(cases)==132
    for j,case in enumerate(cases,1):
        name=f'Case{j:03d}'
        assert case['file']==name+'.lean'
        src=(path/case['file']).read_text()
        if change:src=change(path,src,j)
        group,n,d=read(src)
        assert (n,d,len(group))==tuple(int(case[x]) for x in ('N','d','words'))
        assert str(list(group[0])).replace(' ','')==case['representative']
        assert src.count(f'namespace {name}\n')==1 and src.endswith(f'end {name}\n')
        rows.extend((n,d,*p) for p in group)
        count[n,d]+=len(group)
        imports.append(f'import {name}')
        ws=f'(words {name}.es)'
        binds+= [f'example : {ws}.length = {len(group)} ∧ {ws}.Nodup ∧',
                 f'    ∀ p ∈ {ws}, p.length = {n} ∧ p.head? = some 0 ∧ Exact p {d} := {name}.exact_distance']
    assert len(rows)==len(set(rows))==2706
    assert count=={(9,1):396,(11,2):1870,(13,4):260,(15,7):180}
    expected=''.join(' '.join(map(str,row))+'\n' for row in sorted(rows)).encode()
    assert expected==words.read_bytes()
    return '\n'.join(['import Boundary',*imports,'','open HardPetal.Distance',*binds,''])


def main(path,words):
    data=audit(path,words)
    # A duplicate entry, a displaced noninitial word in a group, a wrong bound,
    # an omitted premise and a substituted module all have to be noticed.
    def mutation(fn):
        def change(path,src,i):
            if i!=1:return src
            changed=fn(src)
            if changed==src:raise RuntimeError('Control was not exercised.')
            return changed
        return change
    same=(path/'Case002.lean').read_text().replace('Case002','Case001')
    # Sorted, distinct, same size, same representative. Alter just the last word.
    sample=(path/'Case001.lean').read_text()
    group,n,d=read(sample)
    first,last=[str(list(p)).replace(' ','') for p in (group[0],group[-1])]
    alt='[0,8,7,6,5,4,3,2,1]'
    assert alt not in sample and first!=last
    for fn in (lambda s:s.replace(last,first,1),lambda s:s.replace(last,alt,1),
               lambda s:s.replace('Exact p 1','Exact p 2',1),
               lambda s:s.replace('(words es).Nodup ∧','True ∧',1),lambda s:same):
        try:audit(path,words,mutation(fn))
        except AssertionError:continue
        raise RuntimeError('Accepted a changed certificate file.')
    print('[OK] Reconstructed all 2706 roots from 132 Lean sources, rejected five edits.')
    with (path/'AllMinima.lean').open('x') as target:target.write(data)


if __name__=='__main__':
    assert len(sys.argv)==3
    main(Path(sys.argv[1]),Path(sys.argv[2]))
