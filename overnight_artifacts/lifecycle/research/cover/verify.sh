#!/usr/bin/env bash
# Reproduce the distribution note independently of the article gate.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
reference="$here/../../logs/cover"
test "$#" -eq 1 && { [[ "$1" == all ]] || [[ "$1" == tables ]]; } || {
    echo "usage: bash verify.sh all|tables" >&2
    exit 2
}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/petal-cover.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
cd "$root"
sha256sum -c "$here/inputs.sha256"
cd "$here"
python3 -I --version
if [[ "$1" == all ]]; then
    g++ --version
    for name in placements families spectrum inverse; do
        echo "Compiling $name.cpp"
        g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic "$name.cpp" -o "$tmp/$name"
    done
    time "$tmp/placements" 5 31 >"$tmp/pos2.tbl"
    time "$tmp/families" 9 43 >"$tmp/fam3.tbl"
    for n in 5 7 9 11 13 15; do
        for name in spectrum inverse; do
            time "$tmp/$name" "$n" >"$tmp/${name}1-$n.tsv"
        done
        cmp "$tmp/spectrum1-$n.tsv" "$tmp/inverse1-$n.tsv"
    done
    for x in "$tmp"/*.tbl "$tmp"/*.tsv; do
        cmp "$x" "$reference/${x##*/}"
    done
    echo "[OK] Every rebuilt table is byte-identical to the archive."
    data="$tmp"
else
    data="$reference"
fi
for unit in moments transfer; do
    time python3 -I -u "$unit.py"
done
time python3 -I -u cross.py "$data/pos2.tbl"
time python3 -I -u raw.py "$data/pos2.tbl" "$data/fam3.tbl"
time python3 -I -u audit.py "$data/fam3.tbl" "$data/pos2.tbl"
time python3 -I -u split.py "$data/fam3.tbl"
time python3 -I -u corrections.py
time python3 -I -u spectrum.py "$data"
cd "$root"
sha256sum --quiet -c "$here/inputs.sha256"
echo "[OK] Distribution note ($1)."
