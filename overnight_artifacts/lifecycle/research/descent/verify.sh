#!/usr/bin/env bash
# Run serially from the complete branch with a writable, private TMPDIR.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
TMPDIR=$(cd "${TMPDIR:-/tmp}" && pwd -P)
test -w "$TMPDIR"
export TMPDIR
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../.."
base=overnight_artifacts/lifecycle
logs="$base/logs/descent"
archive="$logs/distance2"
plates="$base/visual/descent"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/distance-rebuild.XXXXXXXX")
tmp=$(cd "$tmp" && pwd)
trap 'rm -rf -- "$tmp"' EXIT
mode=${1:-quick}
case "$mode" in
    quick|build|all) ;;
    *) echo 'Use quick, build, or all.' >&2; exit 2 ;;
esac
cp "$here/research.sha256" "$tmp/inputs"
python3 -I - "$tmp/inputs" "$base" <<'PY'
from pathlib import Path
import re, sys
d=sys.argv[2]
names='''distance.sha256 Boundary.lean.in DistanceKernel.lean cases.tsv cases.sha256
check-distance.sh distance.py distance.tex distance.pdf examples.py graph.py local.py
long.py maximal.py proofs.py read_proofs.py review.py routes.pdf routes.tex routes.tif
routes.tikz series.py slots.cpp verify.sh ways.py'''.split()
expected={d+'/research/descent/'+s for s in names}
expected.update(d+'/visual/descent/'+s+'.png' for s in ['routes','labels']+
                [f'distance-{j:02d}' for j in (1,6,8,10,11,13,14)])
expected.add('scripts/verify_overnight_marked.py')
expected.update(d+'/research/'+s for s in ('cover/incidence.hpp','cover/spectrum.cpp',
                'cover/inverse.cpp','exchanges/literal.py','exchanges/exchange.py'))
expected.update(d+'/logs/cover/'+s+f'1-{n}.tsv' for s in ('spectrum','inverse') for n in range(5,16,2))
expected.add(d+'/logs/census2')
expected.update(d+'/logs/descent/'+s for s in ('jcheck3','jcheck3.exit','length1.tsv',
                'jprint5out/distance.txt','distance2/distance.tsv','distance2/words.tsv','distance2/maximal.json'))
rows=Path(sys.argv[1]).read_bytes().splitlines()
assert len(rows)==len(expected)==60
assert all(re.fullmatch(rb'[0-9a-f]{64}  [A-Za-z0-9_./-]+',row) for row in rows)
assert {row[66:].decode() for row in rows}==expected
PY
sha256sum --quiet --strict -c "$tmp/inputs"
cmp "$here/research.sha256" "$tmp/inputs"
date -u
python3 -I -u "$here/distance.py" check "$archive"
python3 -I -u "$here/maximal.py" "$archive/words.tsv" "$tmp/maximal.json"
cmp "$tmp/maximal.json" "$archive/maximal.json"
python3 -I -u "$here/local.py"
python3 -I -u "$here/series.py"
python3 -I -u "$here/ways.py"
mkdir "$tmp/archived"
cp "$here"/{routes.pdf,routes.tif,distance.tex,distance.pdf} "$plates/routes.png" "$tmp/archived"
cp "$logs/jprint5out/distance.txt" "$tmp/archived"
python3 -I -u "$here/graph.py" "$tmp/archived"
python3 -I -u "$here/review.py" "$tmp/archived" "$tmp/thumbs"
for i in 01 06 08 10 11 13 14; do
    cmp "$tmp/thumbs/distance-$i.png" "$plates/distance-$i.png"
done
echo '[OK] Archived PDF and all seven rendered tables.'
if [[ "$mode" != quick ]]; then
    mkdir "$tmp/tex"
    cp "$here"/{routes.tex,routes.tikz,distance.tex} "$tmp/tex/"
    (
        cd "$tmp/tex"
        for doc in routes distance; do
            for j in 1 2;do
                pdflatex -halt-on-error -file-line-error -interaction=nonstopmode "$doc.tex" >"$doc-$j.log" || {
                    tail -30 "$doc-$j.log"
                    exit 1
                }
            done
            if grep -E 'Warning|Underfull|Overfull|Missing character' "$doc.log";then exit 1;fi
            grep -F 'Output written' "$doc.log"
        done
        pdftoppm -singlefile -gray -r 600 -tiff -tiffcompression none routes.pdf routes
        pdftoppm -singlefile -gray -r 300 routes.pdf routes
        pdftoppm -singlefile -gray -r 1200 -x 2020 -y 78 -W 1610 -H 1570 routes.pdf labels
        python3 -I - <<'PY'
from PIL import Image
for path,r in [('routes',300),('labels',1200)]:
    with Image.open(path+'.pgm') as image:
        assert image.mode=='L'
        image.save(path+'.png',dpi=(r,r))
PY
        pdftotext -layout distance.pdf distance.txt
    )
    cmp "$here/routes.tif" "$tmp/tex/routes.tif"
    for f in routes labels; do cmp "$plates/$f.png" "$tmp/tex/$f.png";done
    cmp "$logs/jprint5out/distance.txt" "$tmp/tex/distance.txt"
    python3 -I -u "$here/graph.py" "$tmp/tex"
    python3 -I -u "$here/review.py" "$tmp/tex" "$tmp/thumbs"
    echo '[OK] Rebuilt TeX, 300/1200 dpi sheets and uncompressed TIFF.'
    date -u
    time python3 -I -u "$here/long.py"
    time python3 -I -u "$here/distance.py" build "$tmp/distance"
    for f in distance words; do cmp "$archive/$f.tsv" "$tmp/distance/$f.tsv";done
    echo '[OK] Both original censuses and both extensions, full range N=5..15.'
fi
if [[ "$mode" == all ]];then
    bash "$here/check-distance.sh"
fi
sha256sum --quiet --strict -c "$tmp/inputs"
cmp "$tmp/inputs" "$here/research.sha256"
echo "[OK] Descent note, $mode."
date -u
