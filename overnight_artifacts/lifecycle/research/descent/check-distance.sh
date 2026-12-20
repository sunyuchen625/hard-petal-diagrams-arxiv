#!/usr/bin/env bash
# Independent of the article gate. A fresh project and a single joint replay.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
TMPDIR=$(cd "${TMPDIR:-/tmp}" && pwd -P)
test -w "$TMPDIR"
export TMPDIR
here=$(cd "$(dirname "$0")" && pwd)
top=$(cd "$here/../../../.." && pwd)
rel=overnight_artifacts/lifecycle/research/descent
records=overnight_artifacts/lifecycle/logs/descent/distance2/words.tsv
tmp=$(mktemp -d "$TMPDIR/descent.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
cp "$here/distance.sha256" "$tmp/inputs"
test "$(wc -l < "$tmp/inputs")" -eq 42
# Fail before copying or executing any path missing from the expected set.
python3 -I - "$top" "$tmp/inputs" "$rel" "$records" <<'PY'
from pathlib import Path
import re, sys
top=Path(sys.argv[1])
files={str(p.relative_to(top)) for p in (top/'lean/HardPetal').glob('*.lean')}
assert len(files)==31
expected=files|{'lean/lean-toolchain','lean/lakefile.lean',sys.argv[4]}
expected.update(sys.argv[3]+'/'+s for s in ('proofs.py','read_proofs.py','maximal.py',
    'cases.tsv','cases.sha256','DistanceKernel.lean','Boundary.lean.in','check-distance.sh'))
rows=Path(sys.argv[2]).read_bytes().splitlines()
assert len(rows)==len(expected)==42
assert all(re.fullmatch(rb'[0-9a-f]{64}  [A-Za-z0-9_./-]+',row) for row in rows)
assert {row[66:].decode() for row in rows}==expected
PY
(cd "$top" && sha256sum --strict -c "$tmp/inputs")
mkdir -p "$tmp/lean/HardPetal" "$tmp/$rel" "$tmp/$(dirname "$records")"
while read -r hash file; do
    cp "$top/$file" "$tmp/$file"
done <"$tmp/inputs"
cd "$tmp"
sha256sum --quiet --strict -c inputs
test "$(find lean/HardPetal -type f -name '*.lean' | wc -l)" -eq 31
src="$tmp/$rel"
python3 -I "$src/proofs.py" "$records" cases
cmp cases/cases.sha256 "$src/cases.sha256"
cmp cases/cases.tsv "$src/cases.tsv"
test "$(wc -l < cases/cases.sha256)" -eq 132
(cd cases && sha256sum --quiet --strict -c "$src/cases.sha256")
python3 -I "$src/read_proofs.py" cases "$records"
echo '11a8dc144820e973f2a9ec4e39d0d13347bb11eab4618a58ecb4007f8fd2456c  cases/AllMinima.lean' | sha256sum --strict -c -
cp "$src/DistanceKernel.lean" cases/
cp "$src/Boundary.lean.in" cases/Boundary.lean
test "$(grep -c '^example :' cases/Boundary.lean)" -eq 18
(cd cases && sha256sum *.lean) >sources
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)"
test "$ELAN_TOOLCHAIN" = leanprover/lean4:v4.36.0
unset LEAN_PATH LEAN_SRC_PATH
lean --version | grep -F 'version 4.36.0,'
(cd lean && lake build HardPetal.FigureEight)
cd cases
export LEAN_PATH="$PWD:$tmp/lean/.lake/build/lib/lean"
run_lean(){
    local mod="$1"
    shift
    lean -j1 -DElab.async=false -s 16384 -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 || {
        cat "$mod.log"
        return 1
    }
    cat "$mod.log"
    test "$(wc -l < "$mod.log")" -eq "$#"
    for name in "$@"; do
        grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$mod.log"
    done
}
run_lean DistanceKernel HardPetal.Distance.{finite_iff_shorter,certify,relay}
run_lean Boundary HardPetal.Distance.Boundary.{seams,wrap,undo_redo,idle_infinite}
# Only temporary definitions are mutated. Each target must first typecheck using
# the genuine function. The bad version must fail on the specified example.
python3 -I - <<'PY'
from pathlib import Path
import subprocess
source=Path('DistanceKernel.lean').read_text()
a=source.index('def route (')
b=source.index('theorem route_sound',a)
block=source[a:b].replace('route','probe')
lines=Path('Boundary.lean').read_text().splitlines()
attacks=[('b < p.length','True','[(16,1,3)]'),
         ('c < p.length','True','[1,3,0,4,7,5,2,6,8] [(6,9,3)]'),
         ('i < p.length','True','route 9 0 [0,2,4,1,5,8,6,3,7]'),
         ('h < p.length','True','route 0 9 [0,2,4,1,5,8,6,3,7]'),
         ('unitZero (mark p i h)','true','route 0 2 [0,2,4,1,5,8,6,3,7]')]
def test(body,ex):
    program='import DistanceKernel\nopen HardPetal HardPetal.Distance HardPetal.FigureEight\n'
    program+=body+'\n'+ex.replace('route','probe')+'\n'
    return subprocess.run(['lean','-j1','-DElab.async=false','-s','16384','--stdin'],
                          input=program,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
assert len(attacks)==5
for before,after,flag in attacks:
    ex,=[s for s in lines if flag in s and s.startswith('example : route')]
    assert '= false' in ex and block.count(before)==1
    good=test(block,ex)
    assert good.returncode==0 and not good.stdout,good.stdout
    bad=test(block.replace(before,after),ex)
    assert bad.returncode==1 and 'decide' in bad.stdout and 'false' in bad.stdout,bad.stdout
    positive=test(block.replace(before,after),ex.replace('= false','= true'))
    assert positive.returncode==0 and not positive.stdout,positive.stdout
    print('Rejected removal of',before,'for',flag)
PY
for mod in Case???.lean; do
    date -u
    run_lean "${mod%.lean}" "${mod%.lean}.exact_distance"
done
run_lean AllMinima
test "$(find . -maxdepth 1 -name '*.olean' | wc -l)" -eq 135
sha256sum --quiet --strict -c ../sources
sha256sum *.olean >oleans
date -u
leanchecker --fresh --verbose AllMinima 2>&1 | tee checker.log
grep -Fxq 'replaying AllMinima with --fresh' checker.log
sha256sum checker.log
sha256sum --quiet --strict -c oleans
sha256sum --quiet --strict -c ../sources
sha256sum --quiet --strict -c "$src/cases.sha256"
cd "$tmp"
sha256sum --quiet --strict -c inputs
cmp "$here/distance.sha256" inputs
(cd "$top" && sha256sum --quiet --strict -c "$tmp/inputs")
echo '[OK] Fresh joint distance replay, 132 groups, 2706 labelled starts and 18 boundary examples.'
