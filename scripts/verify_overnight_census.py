"""Check both versions of Table S4 against two full C++17 enumerations."""
from pathlib import Path
from runpy import run_path
import re
import subprocess
import tempfile

if not __debug__:
    raise SystemExit('Please enable assertions.')
root = Path(__file__).resolve().parents[1]
src = root / 'overnight_artifacts/lifecycle/checks'
reference = run_path(str(root / 'scripts/verify_overnight_frequency.py'))['expected']
columns = 'N A AxB R D C noV sumV short sumShort pairsShort longX noShortX multiple triggers shortExit oneExit delayed'.split()


def printed(path):
    text = path.read_text()
    assert text.count(r'\label{tab:frequency}') == 1
    head = text.split(r'\label{tab:frequency}')[1].split(r'\midrule')[0]
    assert ''.join(head.split()).endswith(r'\(N\)&\(A_N\)&\(A_N\capB_N\)&\(R_N\)&\(D_N\)&\(C_N\)\\')
    body = text.split(r'\label{tab:frequency}')[1].split(r'\midrule')[1].split(r'\bottomrule')[0]
    rows = []
    for line in body.strip().splitlines():
        assert line.endswith(r'\\')
        cells = line[:-2].strip().split('&')
        assert len(cells) == 6
        assert all(re.fullmatch(r'\d{1,3}(?:,\d{3})*', c.strip()) for c in cells)
        rows.append(tuple(int(x.replace(',','')) for x in cells))
    assert rows == [(n, *reference[n][:5]) for n in (5,7,9,11,13)], (path,rows)
    return rows


def exact(executable, n):
    result = subprocess.run([str(executable),str(n)], capture_output=True, text=True, check=True)
    hdr, values = result.stdout.splitlines()
    assert hdr.split() == columns
    row = tuple(map(int,values.split()))
    assert row[0] == n and len(row) == len(columns)
    if executable.name == 'census_order':
        facts = re.fullmatch(r'classes (\d+), sum of weights (\d+)\s*', result.stderr)
        assert facts and int(facts[1]) > 0 and int(facts[2]) == row[1]
        print('N',n,result.stderr.strip())
    else:
        assert not result.stderr
    return row


if __name__ == '__main__':
    rows = printed(root/'paper/supplement.tex')
    assert printed(root/'paper/zh/supplement.tex') == rows
    with tempfile.TemporaryDirectory(prefix='petal-census-') as tmp:
        programs = []
        for name in ('census','census_order'):
            path = Path(tmp)/name
            subprocess.run(['g++','-std=c++17','-O3','-UNDEBUG','-Wall','-Wextra',
                            str(src/(name+'.cpp')),'-o',str(path)],check=True)
            programs.append(path)
        print(' '.join(columns),flush=True)
        for line in rows:
            n = line[0]
            original,quotient = [exact(path,n) for path in programs]
            assert original == quotient and original[:6] == line, (line,original,quotient)
            assert original[1:7]+(original[9],) == reference[n], (original,reference[n])
            trigger_totals = {5:(0,0,0,0), 7:(0,0,0,0), 9:(792,396,396,0),
                              11:(39248,28820,29656,1870), 13:(3470896,2756598,3017326,238290)}
            assert original[-4:] == trigger_totals[n]
            assert original[1]-original[4] == sum(original[-2:])
            print(*original,flush=True)
    print('[OK] Both implementations, every printed row and the stored reference agree.')
