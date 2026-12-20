#!/usr/bin/env bash
# Independent of the 169-module article gate. The four local dependencies
# are re-elaborated in a fresh work directory. Use Lean 4.36.0.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
export TMPDIR="${TMPDIR:-/tmp}"
test -n "$TMPDIR"
here=$(cd "$(dirname "$0")" && pwd)
top=$(cd "$here/../../../.." && pwd)
source="$top/lean"
tmp=$(mktemp -d "$TMPDIR/nested.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
project="$tmp/lean"
mkdir -p "$project/HardPetal" "$project/HardPetalProofs"
manifest="$tmp/nested.sha256"
cp "$here/nested.sha256" "$manifest"
test "$(wc -l < "$manifest")" -eq 40
(cd "$top" && sha256sum -c "$manifest")
cp "$source"/{lakefile.lean,lean-toolchain} "$project/"
cp "$source"/HardPetal/*.lean "$project/HardPetal/"
cp "$source"/HardPetalProofs/Chord{Runs,Pair,Contract,Insertion}.lean "$project/HardPetalProofs/"
# Freeze the expected bytes before either Lake or Lean sees the staged tree.
grep '  lean/' "$manifest" >"$tmp/library.sha256"
test "$(wc -l < "$tmp/library.sha256")" -eq 37
(cd "$tmp" && sha256sum --quiet -c library.sha256)
export ELAN_TOOLCHAIN="$(cat "$project/lean-toolchain")"
test "$ELAN_TOOLCHAIN" = leanprover/lean4:v4.36.0
lean --version | grep -F 'version 4.36.0,'
unset LEAN_PATH
(cd "$project" && lake build HardPetal.FigureEight HardPetal.GammaSuperRigid)
lib="$project/.lake/build/lib/lean"
export LEAN_PATH="$tmp:$lib"
cd "$tmp"
for file in ChordRuns ChordPair ChordContract ChordInsertion; do
    cp "$project/HardPetalProofs/$file.lean" .
done
cp "$here/Nested.lean" Nested.lean
cp "$here/Cases.lean.in" Cases.lean
sed -n -e 's|  lean/HardPetalProofs/|  |p' \
       -e 's|  overnight_artifacts/lifecycle/research/exchanges/Nested.lean$|  Nested.lean|p' \
       -e 's|  overnight_artifacts/lifecycle/research/exchanges/Cases.lean.in$|  Cases.lean|p' \
       "$manifest" >targets.sha256
test "$(wc -l < targets.sha256)" -eq 6
sha256sum -c targets.sha256
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|implemented_by|unsafe|trustCompiler|sorryAx|ofReduceBool)([^[:alnum:]_]|$)' Nested.lean Cases.lean; then
    exit 1
fi
lean --version
for mod in ChordRuns ChordPair ChordContract ChordInsertion Nested Cases; do
    sha256sum "$mod.lean"
    lean -j1 -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
    cat "$mod.log"
done
for mod in Nested Cases; do
    n=4
    if [[ "$mod" == Cases ]]; then n=6; fi
    test "$(wc -l < "$mod.log")" -eq "$n"
    test "$(grep -c 'depends on axioms:' "$mod.log")" = "$n"
    if grep -vE "^'HardPetal\.Chords\.Nested\.[[:alnum:]_.]+' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$" "$mod.log"; then
        exit 1
    fi
done
expected='depends on axioms: [propext, Classical.choice, Quot.sound]'
for name in common_iff executable_iff arbitrary_iff recut_iff; do
    grep -Fxq "'HardPetal.Chords.Nested.$name' $expected" Nested.log
done
for name in forward_and_reverse outer_fails inner_fails independent_witnesses after_turn no_recut_exchange; do
    grep -Fxq "'HardPetal.Chords.Nested.Cases.$name' $expected" Cases.log
done
test "$(grep -c '^example :' Cases.lean)" = 15
# Lean 4.36 prints one replay line for the requested target, even when
# --fresh includes all its imports. Obtain all six confirmations directly.
for mod in ChordRuns ChordPair ChordContract ChordInsertion Nested Cases; do
    date -u
    leanchecker --fresh --verbose "$mod" 2>&1 | tee "$mod.checker.log"
    grep -Fxq "replaying $mod with --fresh" "$mod.checker.log"
    sha256sum "$mod.checker.log"
done
sha256sum --quiet -c targets.sha256
sha256sum --quiet -c library.sha256
cmp "$manifest" "$here/nested.sha256"
(cd "$top" && sha256sum --quiet -c "$manifest")
echo "[OK] Replayed the common-basepoint criterion and its interface tests."
