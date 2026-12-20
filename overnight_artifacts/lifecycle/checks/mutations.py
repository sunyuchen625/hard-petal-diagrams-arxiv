"""Run only inside a disposable directory. Reject an unrelated failure.

The tests of printed S1 data take as input the independently replayed
layer matrix. The full gate recomputes it before running these tests.
"""
from pathlib import Path
import os
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Run without optimization")
assert Path('scripts/verify_all.py').exists()
M, S = 'paper/main.tex', 'paper/supplement.tex'
load = 'from runpy import run_path; from pathlib import Path; '
def module(unit):
    return f"u=run_path('scripts/verify_overnight_{unit}.py'); "


pair = ("m=Path('paper/main.tex').read_text(); "
        "s=Path('paper/supplement.tex').read_text(); ")
data = module('manuscript') + pair
table = data + "u['nonincreasing'](s,[[0,9,0,0],[0,9,1584,0],[0,9,1628,240786]," \
               "[7,171,2002,252902],[14,1503,45375,388492]])"
art = "run_path('scripts/verify_overnight_figures.py',run_name='__main__')"
surface = 'overnight_artifacts/lifecycle/checks/extension.py'
fiber = f"g=run_path('{surface}'); "
cases = [
    ('reversed visit order', surface, 'j + (1 if out else -1)', 'j - (1 if out else -1)',
     fiber+"g['ribbon'](3,True)", 'turn[mate[j,out]] == target'),
    ('missing passage switch', surface, '((j+1+m)%(2*m),False)', '((j+1)%(2*m),False)',
     fiber+"g['ribbon'](3,False)", '== long_faces|bigons'),
    ('collar at negative z', surface, '2-abs(z)', '2-z', fiber+"g['cylinder']()",
     'assert q == via_pieces'),
    ('P9 pairing', M, '5/marked,7/paired', '6/marked,7/paired', art, 'assert set(arcs)'),
    ('L9 direction', M, '(4.88,4.45)--(4.23,4.45)', '(4.23,4.45)--(4.88,4.45)', art, 'assert any(all(contains'),
    ('S3 rational coordinate', S, '&(6,29/4)&(10,29/4)', '&(6,28/4)&(10,29/4)', art, 'assert actual==s5'),
    ('first X base', S, 'X_{10,8,11}', 'X_{8,8,11}', data+"u['paths'](m,s)", 'in exchanges(p)'),
    ('first peak', S, r'\(L_{9}\) to \((0,2,5,1,4,6,3)\), peak \(13\)',
     r'\(L_{9}\) to \((0,2,5,1,4,6,3)\), peak \(11\)', data+"u['paths'](m,s)", 'peak == int(cap)'),
    ('S1 exit', S, r'&26&\(C,D\)&\(B\)', r'&26&\(C,D\)&\(E\)', table, '== d'),
    ('S3 layer', S, '7 & 171 & 2{,}002', '0 & 171 & 2{,}002', table, 'matrix == counts'),
    ('wrong layer index', S, r'u\in S_3 & 7 & 171', r'u\in S_4 & 7 & 171',
     table, 'assert label =='),
    ('negative layer count', S, r'u\in S_3 & 7 & 171', r'u\in S_3 & -7 & 171',
     table, 'bad layer entry'),
    ('wrong layer heading', S, '|u|=7 & |u|=9', '|u|=5 & |u|=9',
     table, "join(head.split())"),
    ('negative exchange base', S, 'X_{10,8,11}', 'X_{-10,8,11}',
     data+"u['paths'](m,s)", 'bad printed instruction'),
    ('Table 1 offset', M, r'2k,\ 2(k-4-i)', r'2k,\ 2(k-4-i)+1',
     data+"u['edge_tables'](m,s)", 'offset%2 == 0'),
    ('S2 residue', S, '$(11+2i,4k-1-2i)$ & $9$', '$(11+2i,4k-1-2i)$ & $8$',
     data+"u['edge_tables'](m,s)", 'sum(e)%n==value'),
    ('S3 range', S, r'$(2k+6+2i,2k+2-2i)$ & $9$ & $0\le i\le k-4$',
      r'$(2k+6+2i,2k+2-2i)$ & $9$ & $0\le i\le k-5$',
      data+"u['edge_tables'](m,s)", 'assert got==dict'),
    ('S4 obstruction count', 'paper/zh/supplement.tex', '12,942,342', '12,942,343',
      module('census')+"u['printed'](Path('paper/zh/supplement.tex'))", 'assert rows =='),
    ('odd runs', 'scripts/verify_overnight_chords.py', 'if odd == 1:', 'if odd == 3:',
      module('chords')+"u['small'](5)", '== set(by_runs(p))'),
    ('untouched survivor', 'scripts/verify_overnight_inflation.py', "'D4','D2','D1','D1'",
     "'D2','D5','D2','D0'", module('inflation')+"u['reduction'](9)", 'v not in touched'),
    ('tail at m=6', 'scripts/verify_overnight_petaluma.py', 'f = [Fraction(comb(m, t),',
     'f = [Fraction(comb(m, t)+int(m==6 and t==3),',
      module('petaluma')+"u['bounds']()", 'tail <= Fraction'),
    ('shortening parity', 'scripts/verify_overnight_peaks.py', 'd = (at-bt) % len(p)',
     'd = (bt-at) % len(p)', module('peaks')+"u['check'](4)", 'assert d%2'),
    ('switch reversal', 'scripts/verify_overnight_frequency.py',
     'p[j-1:0:-1]', 'p[1:j]', module('frequency')+"u['check'](7)", 'assert d=='),
]


block_cases = [
    ('last block insertion direction', S, 'I^{-}_{11,15}', 'I^{+}_{11,15}',
     module('shields')+"u['records']()", 'different printed block data'),
    ('third block height', 'paper/zh/supplement.tex', 'X_{12,7,14}', 'X_{12,7,15}',
     module('shields')+"u['records']()", 'different printed block data'),
    ('wrong sign in ambient path', S, 'I^{-}_{11,15}', 'I^{+}_{11,15}',
     module('shields')+"u['restore']((0,),0,*u['read_tex']('paper/supplement.tex')[15],15)",
     'assert {(m,v+1),(m+1,v)}<=pairs'),
    ('wrong height in ambient path', 'paper/zh/supplement.tex', 'X_{12,7,14}', 'X_{12,7,13}',
     module('shields')+"u['restore']((0,),0,*u['read_tex']('paper/zh/supplement.tex')[13],13)",
     'assert {(m,v+1),(m+1,v)}<=pairs'),
    ('recut first block', S, 'G_{9}=(4,8,3,7,0,2,5,1,6)', 'G_{9}=(0,2,5,1,6,4,8,3,7)',
     module('shields')+"u['restore']((0,),0,*u['read_tex']('paper/supplement.tex')[9],9)",
     'exchange splits the exterior'),
    ('lost repeated block', 'scripts/verify_overnight_shields.py',
     'extra=(0,)*(slack//8)', 'extra=()',
     module('shields')+"u['construct']((0,),(0,),8,u['records'](),True)", 'assert len(q)==N'),
]


label_cases = [
    ('Table 1 branch', 'paper/zh/main.tex', r'\(4k+1\)&\(2k-3', r'\(4k-1\)&\(2k-3',
     module('manuscript')+"u['edge_tables'](Path('paper/zh/main.tex').read_text(),Path('paper/zh/supplement.tex').read_text())", 'row[:-4]'),
    ('Table 1 offset heading', M, r'\((\ell,\delta)\)&block starts', r'\((\delta,\ell)\)&block starts',
     data+"u['edge_tables'](m,s)", 'count(header'),
    ('S2 branch in caption', S, r'Cyclic edges of $\Omega_{4k+1}$ for $k\ge3$', r'Cyclic edges of $\Omega_{4k-1}$ for $k\ge3$',
     data+"u['edge_tables'](m,s)", 'in caption'),
    ('S3 range in caption', 'paper/zh/supplement.tex', r'$\Omega_{4k-1}$ 的循环边，$k\ge5$', r'$\Omega_{4k-1}$ 的循环边，$k\ge4$',
     module('manuscript')+"u['edge_tables'](Path('paper/zh/main.tex').read_text(),Path('paper/zh/supplement.tex').read_text())", 'in caption'),
]


edits=[]
def execute(work, source, old, new, cmd, reason, name, env=None):
    edits.append((source,old,new))
    f = work/source
    before = f.read_text()
    assert before.count(old) == 1, (name, old, before.count(old))
    for trial in (False, True):
        if trial:
            f.write_text(before.replace(old,new))
        result = sp.run(cmd, cwd=work, text=True, stdout=sp.PIPE, stderr=sp.STDOUT, env=env)
        msg = result.stdout
        if not trial:
            assert result.returncode == 0, (name, 'clean control failed', msg[-2000:])
        else:
            assert result.returncode > 0 and reason in msg, (name, 'wrong failure', msg[-1800:])
            if source.endswith('.lean'):
                assert 'error' in msg and 'unknown module' not in msg
            else:
                assert 'AssertionError' in msg
            print(f'{name} | {source}:{1+before[:before.index(old)].count(chr(10))} | '
                  f'{old!r} -> {new!r} | control=0 altered={result.returncode} | '
                  + next(t.strip()[:200] for t in msg.splitlines() if reason in t), flush=True)
            f.write_text(before)
    assert f.read_text() == before


if __name__ == '__main__':
    with TemporaryDirectory(prefix='petal-negative-') as tmp:
        root = Path(tmp)
        for f in [Path(surface),Path(M),Path(S),Path('lean/HardPetalProofs/ShieldCertificates.lean'),
                  Path('lean/HardPetalProofs/TriplePaths.lean'),Path('paper/zh/main.tex'),Path('paper/zh/supplement.tex'),
                  *Path('scripts').glob('verify*.py')]:
            (root/f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f,root/f)
        for label,filename,old,new,body,needle in cases+block_cases+label_cases:
            execute(root,filename,old,new,[sys.executable,'-I','-c',load+body],needle,label)
        scratch = Path(sys.argv[1]).resolve(strict=True)
        lib = Path('lean/.lake/build/lib/lean').resolve(strict=True)
        mp = sp.check_output(['lake','env','printenv','LEAN_PATH'],
                             cwd=os.environ['MATHLIB4_DIR'],text=True).strip()
        env = dict(os.environ,LEAN_PATH=f'{scratch}:{lib}:{mp}')
        shutil.copyfile('lean/lean-toolchain',root/'lean-toolchain')
        lean = 'FiniteEstimates.lean'
        shutil.copyfile(Path('lean/HardPetalProofs')/lean,root/lean)
        execute(root,lean,'6*Real.exp 2 < 48 :=','6*Real.exp 2 < 42 :=',
                ['lean','-j1',lean], 'linarith failed', 'false moment bound', env=env)
        lean = 'BlockTheorem.lean'
        shutil.copyfile(Path('lean/HardPetalProofs')/lean,root/lean)
        execute(root,lean,'if M=9 then 0 else','if M=9 then 7 else',
                ['lean','-j1',lean], 'nine hp', 'transposed survivor at nine', env=env)
        execute(root,lean,'if M=15 then 10 else (M+13)/2','if M=15 then 10 else (M+11)/2',
                ['lean','-j1',lean], 'rewrite',
                'survivor off by one', env=env)
        lean = 'ShieldCertificates.lean'
        shutil.copyfile(Path('lean/HardPetalProofs')/lean,root/lean)
        execute(root,lean,'.I 13 16 true','.I 13 16 false',
                ['lean','-j1',lean], 'decide', 'reversed block insertion', env=env)
        lean = 'TriplePaths.lean'
        shutil.copyfile(Path('lean/HardPetalProofs')/lean,root/lean)
        execute(root,lean,'.I 11 15 true','.I 11 15 false',
                ['lean','-j1',lean], 'decide', 'bad shortened insertion', env=env)
        assert len(cases)==23
        assert len(block_cases)==6
        assert len(label_cases)==4
        assert len(edits)==len(cases)+len(block_cases)+5+len(label_cases)==38
        assert len(set(edits))==37
        assert edits.count((S,'I^{-}_{11,15}','I^{+}_{11,15}'))==2
        print('[OK] 38 rejection tests with positive controls, 37 distinct edits.')
