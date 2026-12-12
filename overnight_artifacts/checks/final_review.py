"""Post-build review of this audit against its immutable tag and opening commit."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from subprocess import check_output

base = 'baseline-pre-astra-20261213-0129'
art = Path('overnight_artifacts')
logs = art / 'logs'
modules = {'SharpProbability', 'ExchangeCount', 'Petaluma'}
standard = {'propext', 'Quot.sound', 'Classical.choice'}
assert check_output(['git','rev-parse',base+'^{}']).startswith(b'0bee5a7')
assert check_output(['git','branch','--show-current']).strip() == b'astra-overnight-20261213-0129'
for stage, total in [('A',4), ('C',5), ('D',6), ('D-review',6), ('final',6)]:
    gate = (logs/f'gate-{stage}.log').read_text()
    assert gate.endswith('exit=0\n') and 'ALL VERIFICATION GATES PASSED!' in gate
    assert '[FAIL]' not in gate and '[WARN]' not in gate
    assert re.findall(r'^\[Gate (\d)\]',gate,re.M) == list('12345678')
    assert '[PASS] lean/HardPetalProofs verified.' in gate
    assert 'Generating latexdiff PDFs against '+base in gate
    programs = re.findall(r'^  -> python3 -I (scripts/\S+\.py)$',gate,re.M)
    assert len(programs) == total
    if stage in ('D','D-review','final'):
        assert set(programs) == {str(p) for p in Path('scripts').glob('verify*.py')}
        assert not re.search(r'^.*\b(?:warning|error):',gate,re.M)
    print(stage,'gate: exit 0, all 8 stages,',total,'Python programs')
for path in ('paper/references.bib', 'scripts/verify_all.py', 'scripts/verify_small_n.py',
             'scripts/verify_overnight_gate.sh', 'lean/HardPetalProofs/verify.sh',
             'paper/supplement.tex', 'paper/zh/supplement.tex'):
    ref = 'a4a82a4' if path.endswith('gate.sh') else base
    old = check_output(['git','show',ref+':'+path])
    new = Path(path).read_bytes()
    if path.endswith('.tex'):
        old, new = [next(t for t in re.findall(rb'\\begin\{table\}.*?\\end\{table\}',src,re.S)
                         if rb'\label{tab:sample}' in t) for src in (old, new)]
        path += ' (Table S4)'
    assert old == new, path
    print('Identical to',ref,sha256(new).hexdigest(),path)
assert not check_output(['git','diff','--name-only',base,'--','lean/HardPetal','lean/HardPetal.lean',
                          'lean/lean-toolchain','lean/lakefile.lean'])
units = 'lean/HardPetalProofs/units.txt'
original = check_output(['git','show',base+':'+units],text=True).split()
current = Path(units).read_text().split()
assert [s for s in current if s not in modules] == original
assert Counter(current) == Counter(original) + Counter(modules)
print('Base Lake sources unchanged, all independent compilation units retained in order')
files = sorted(Path('lean').glob('**/*.lean'))
files = [p for p in files if '.lake' not in p.parts]
assert len(files) == 87
native = 0
for p in files:
    s = p.read_text()
    assert not re.search(r'\b(sorry|admit|axiom)\b', s), p
    native += len(re.findall(r'\bnative_decide\b',s))
assert native == 6
print(len(files),'Lean sources, 0 placeholders or custom axioms,',native,'native_decide sites')

def axiom_check(version):
    log = (logs/f'{version}-axioms.log').read_text().splitlines()
    names = {s[6:] for s in log if s.startswith('AXIOM ')}
    assert len(names) == 6 and all(s.endswith('._native.native_decide.ax_1_1') for s in names)
    seen, subjects, affected = set(), {}, set()
    groups = Counter()
    for row in log:
        if row.startswith('MODULE '):
            mod = row[7:]
            seen.add(mod)
        elif row.startswith('THM '):
            thm, deps = row[4:-1].split(' #[',1)
            assert (mod,thm) not in subjects and row.endswith(']')
            axioms = set(deps.split(', ')) if deps else set()
            subjects[mod,thm] = axioms
            assert axioms <= standard | names, row
            if axioms & names:
                assert mod not in modules
                affected.add(thm)
            groups['native' if axioms & names else deps or 'none'] += 1
    prints = {s.split("' depends on axioms:")[0].split("' does not depend")[0][1:]
              for s in log if s.startswith("'")}
    assert prints <= {thm for mod,thm in subjects}
    invocations = sum(s.startswith("'") for s in log)
    print(version, len(seen), 'modules,',invocations,'#print axioms,',len(prints),'distinct printed names,',len({thm for mod,thm in subjects}),'distinct names,',len(subjects),
          'theorems incl. auxiliaries,',dict(groups))
    return seen, prints, names, affected, {k:v for k,v in subjects.items() if k[1] in prints}

before, printed, generated, trust, dependencies = axiom_check('base')
after, checked, final_generated, final_trust, updated = axiom_check('final')
assert len(dependencies) == 1213 and len(updated) == 1241
assert all(updated[key] == value for key, value in dependencies.items())
print('All 1213 original noninternal statements have identical axiom sets')
assert len(before) == 83 and after == before | modules and printed <= checked
assert final_generated == generated and final_trust == trust and len(trust) == 25
print('Same six compiler-generated axioms and same 25 dependent theorems as at baseline')
lake = (logs/'final-lake-probability.log').read_text()
assert 'Build completed successfully' in lake
decls = set()
for stem in sorted(modules):
    path = Path(f'lean/HardPetalProofs/{stem}.lean')
    digest = sha256(path.read_bytes()).hexdigest()
    assert digest+'  '+path.name in (logs/'A-sources.sha256').read_text().splitlines()
    tex = path.read_text()
    declared = set(re.findall(r'^(?:private )?(?:theorem|lemma) (\S+)',tex,re.M))
    requested = set(re.findall(r'^#print axioms PetalProbability\.(\S+)',tex,re.M))
    actual = re.findall(r"^info: "+stem+r"\.lean:\d+:\d+: '(?:_private\.\w+\.0\.)?PetalProbability\.(\S+)' depends on axioms: \[(.*)\]",lake,re.M)
    assert declared == requested == {s for s,deps in actual}, (stem,declared,actual)
    assert all(set(deps.split(', ')) <= standard for name,deps in actual)
    print(stem,len(actual),'named theorem prints (including private), all standard')
    decls |= declared
assert len(decls) == 25

main = Path('paper/main.tex').read_text()
abstract = main.split(r'\begin{abstract}')[1].split(r'\end{abstract}')[0]
count = len(re.sub(r'\\\(.*?\\\)','x',abstract,flags=re.S).split())
assert 150 <= count <= 250
md = Path('submission/SUBMISSION_PACKAGE.md').read_text()
system = md.split('## 系统摘要')[1].split('## 上传文件')[0]
plain = abstract.replace(r'\(','').replace(r'\)','').replace(r'\ge','≥').replace(r'\bmod','mod')
plain = plain.replace('N^{-2}', '1/N²').replace('e^{-2}', 'e⁻²')
assert ''.join(plain.split()) == ''.join(system.replace('−','-').split())
decl = main[main.index(r'\section*{Statements'):main.index(r'\bibliographystyle')]
for key, number in [('lem:return-disks','3.1'),('lem:closed-braid','3.2'),('thm:petaluma','5.1')]:
    decl = decl.replace(r'\ref{'+key+'}',number)
assert decl.strip() == Path('submission/declarations-snippet.tex').read_text().strip()
print('Abstract:', count,'words with inline math counted once. System abstract and declarations match.')

for path in ('paper/main', 'paper/supplement', 'paper/zh/main', 'paper/zh/supplement',
             'submission/initial-cover-letter','submission/title-page-and-declarations',
             'overnight_artifacts/diff/diff_main','overnight_artifacts/diff/diff_supplement'):
    pdf = path+'.pdf'
    log = Path(path+'.log').read_text()
    defects = re.findall(r'^.*(?:^!|Overfull|Underfull|[Ww]arning:|Missing character|Undefined control sequence).*$',log,re.M)
    assert not defects, (pdf,defects)
    pages = re.search(r'Pages: +(\d+)',check_output(['pdfinfo',pdf],text=True))[1]
    fonts = check_output(['pdffonts',pdf],text=True).splitlines()[2:]
    assert fonts and all(line.split()[-5] == 'yes' and 'Type 3' not in line for line in fonts)
    pdftext = check_output(['pdftotext','-layout',pdf,'-'],text=True)
    assert '??' not in pdftext
    if path in ('paper/main', 'paper/zh/main', 'submission/title-page-and-declarations'):
        row = next(s for s in pdftext.split('\f')[0].splitlines() if '57M25' in s)
        assert re.search(r'2000.*57M25.*05A16.*68R05',row)
        print('MSC:',row.strip())
    print(f'{pdf} {pages} pages, all {len(fonts)} fonts embedded, clean references, no box or font warnings')

for path in ('paper/main.tex','paper/supplement.tex','paper/zh/main.tex','paper/zh/supplement.tex'):
    old = check_output(['git','show',base+':'+path])
    if not path.startswith('paper/zh/'):
        assert old == (art/'diff'/('old_'+Path(path).name)).read_bytes()
    new = Path(path).read_bytes()
    tables = re.findall(rb'\\begin\{tabular\}.*?\\end\{tabular\}',new,re.S)
    assert tables == re.findall(rb'\\begin\{tabular\}.*?\\end\{tabular\}',old,re.S)
    assert len(tables) == (4 if 'supplement' in path else 1)
    arrays = re.findall(rb'\\begin\{array\}.*?\\end\{array\}',new,re.S)
    assert arrays == re.findall(rb'\\begin\{array\}.*?\\end\{array\}',old,re.S)
    assert len(arrays) == (7 if 'supplement' in path else 3)
    print(path,len(tables),'tabular bodies and',len(arrays),'arrays identical to baseline')

v39 = (logs/'final-python39.log').read_text()
v3 = (logs/'gate-final.log').read_text().split('[Gate 4]')[1].split('[PASS] Python verification suite finished.')[0]
assert '"python": "3.9.6"' in v39 and '"python": "3.14.6"' in v3

def script_results(s):
    arr = re.split(r'^.*?python3 -I (scripts/\S+\.py)\s*$',s,flags=re.M)
    result = {}
    for name,out in zip(arr[1::2],arr[2::2]):
        result[name] = [t.rstrip() for t in out.strip().splitlines()
                        if t != 'exit=0' and not re.match(r'  "(?:python|platform|seconds)"',t)]
    return result

earlier, current = script_results(v39), script_results(v3)
assert v39.count('exit=0') == 6 and earlier.keys() == current.keys() and len(earlier) == 6
for name,rows in sorted(earlier.items()):
    assert rows == current[name], name
    print(name, 'identical results on Python 3.9 and 3.14,',len(rows),'lines excluding runtime and versions.')
