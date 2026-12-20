#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  echo 'Usage: ./verify.sh /path/to/mathlib4' >&2
  exit 2
fi
source_dir=$(cd "$(dirname "$0")" && pwd)
mathlib_dir=$(cd "$1" && pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/hard-petal-verify.XXXXXXXX")
math_path=$(cd "$mathlib_dir" && lake env printenv LEAN_PATH)
word_dir=$(cd "$source_dir/.." && pwd)
(cd "$word_dir" && lake build HardPetal.LinearFamily HardPetal.OmegaBlockers HardPetal.OmegaCandidates HardPetal.OmegaReductionMoves HardPetal.OmegaRigidity HardPetal.OmegaSpectrum HardPetal.Lemma21 HardPetal.FigureEight HardPetal.GammaSuperRigid HardPetal.Lanes.Nine)
word_path="$word_dir/.lake/build/lib/lean"
export LEAN_PATH="$scratch:$word_path:$math_path"
cd "$source_dir"
lean --version
git -C "$mathlib_dir" rev-parse HEAD
for unit in ReturnGrid OriginalGrid Scene Endpoints ReturnReal AmbientTriangle LinearSeparation RelativeTriangle GridEmbedding RealScene Boundary ChartMove SideChart FloorChart CapChart Frames Rectangles NormalizedDisk Compose DiskMoves PaperCoordinates ManuscriptRows Polyhedral Checked
do
  echo "Geometry/$unit"
  (cd Geometry && lean -j1 -o "$scratch/$unit.olean" "$unit.lean")
done
lean -j1 -o "$scratch/HardPetalReferee.olean" HardPetalReferee.lean
[ -s units.txt ] || { echo 'Missing or empty units.txt' >&2; exit 1; }
units=$(cat units.txt)
listed=$(printf '%s\n' HardPetalReferee $units | LC_ALL=C sort)
found=$(printf '%s\n' *.lean | sed 's/\.lean$//' | LC_ALL=C sort)
[ "$listed" = "$found" ] || { echo 'units.txt does not match the Lean sources' >&2; exit 1; }
for unit in $units
do
  echo "$unit"
  lean -j1 -o "$scratch/$unit.olean" "$unit.lean"
done
echo "$scratch"
