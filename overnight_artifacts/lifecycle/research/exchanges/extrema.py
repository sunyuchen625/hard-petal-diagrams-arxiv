"""Worst-case output lengths, action domains and strict test controls."""
from itertools import combinations
from math import isqrt
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('Assertions required.')
here=Path(__file__).resolve().parent
module=runpy.run_path(str(here/'literal.py'))
analyse,positions,literal,perform,key=(module[k] for k in ('analyse','positions','literal','perform','key'))


def concatenate(parts):
    p=[0]
    for m in parts:
        x=p[-1]
        p.extend(x+(k if not k%2 else 2*m-k) for k in range(1,2*m+1))
    return tuple(p)


def inspect(parts,direct):
    p=concatenate(parts)
    n=sum(parts)
    N=2*n+1
    a=analyse(p)
    assert len(a.moves)==2*(n-len(parts))
    total=sum(m.certificate[1] for m in a.moves)
    assert total==sum((m-1)*(2*n-m) for m in parts)
    # This covers every block edge, including interleaved directions.
    assert all(m.certificate[1]==m.radius for m in a.moves)
    assert all(k>=1 for b,k in a.isolated)
    assert len(a.cover)==n+1
    assert N*N>=2*total and (N*N-2*total)**2>=8*n*N*N
    if direct:
        iso,allowed=literal(p)
        assert len(allowed)==len(a.moves)
        assert [set(positions(x,N)) for x in a.isolated]==iso
        assert {key(m,N):set(positions(m.certificate,N)) for m in a.moves}==allowed
    return total


def test():
    # Every ordered composition (all possible partial sums).
    count=0
    for n in range(2,13):
        for q in range(n):
            for t in combinations(range(1,n),q):
                parts=[y-x for x,y in zip((0,)+t,t+(n,))]
                inspect(parts,True)
                count+=1
    print('All',count,'ordered compositions of n=2..12 agree with the original definition.')
    for n in (13,25,80,150,250,512,1024,2048,5000,10000,20000):
        q=isqrt(n//2)
        sizes=[n//q+(i<n%q) for i in range(q)]
        W=inspect(sizes,False)
        print('n',n,'q',q,'W',W)
    # The permutation count is not the number of cyclic successor words.
    p=(0,3,2,1,4)
    a=analyse(p)
    pairs={key(m,5):perform(p,m) for m in a.moves}
    x,y=pairs[0,2],pairs[1,3]
    assert x!=y and any(x[i:]+x[:i]==y for i in range(5))
    print('Distinct actions on five heights can give the same cyclic successor.')


def controls():
    mutations=(
        ('open ends (internal invariant)','if y <= hi:', 'if y < hi:'),
        ('miss a strict crossing','if y <= hi:', 'if y <= hi+1:'),
        ('reverse scan','_first(edges[::-1])[::-1]', '_first(edges)'),
        ('basepoint coordinate','(2*(t+1-back[t])-1) % N', '(2*(t+1-back[t])+1) % N'),
        ('cover paths','i += 2','i += 1'),
        ('inner certificate','Move(h, r, i, j, cert[i])','Move(h, r, i, j, cert[j])'),
        ('outer edge','and cert[j][1]:',':'),
        ('reverse a certificate distance','i-2*a, i+2*b','i+2*a, i+2*b'),
        ('accept a missing blocker','if every:', 'if False:'),
        ('accept an unblocked exchange','and not marked[j]:','and False:'),
    )
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        (root/'literal.py').write_bytes((here/'literal.py').read_bytes())
        text=(here/'exchange.py').read_text()
        script=root/'exchange.py'
        expected=('assert (a < lo < b < hi)',)+('assert [set(positions(x,N))',)*3+(
            'assert len(cover)==', 'assert len(choices)==', 'assert len(choices)==',
            'assert confirm(p,a.blockers)==','assert confirm(p,a.blockers,every=True)==',
            'assert confirm(p,a.blockers)==')
        for (title,a,b),location in zip(mutations, expected, strict=True):
            assert text.count(a)==1,a
            script.write_text(text.replace(a,b))
            r=subprocess.run([sys.executable,'-I',str(root/'literal.py'),'7'],cwd=root,
                             capture_output=True,text=True,timeout=20)
            assert r.returncode==1 and 'AssertionError' in r.stderr,(title,r.returncode,r.stderr[:300])
            cut=r.stderr.splitlines()
            assert cut[-2].strip().startswith(location),(title,r.stderr)
            print('Rejected',title,cut[-2].strip(),cut[-1])


if __name__=='__main__':
    test()
    controls()
    print('[OK] Extremal words and ten negative controls.')
