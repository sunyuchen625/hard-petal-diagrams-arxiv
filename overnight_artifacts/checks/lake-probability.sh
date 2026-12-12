#!/bin/bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
source_dir=${1:-lean/HardPetalProofs}
mathlib=$(cd "${MATHLIB4_DIR:?}" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/petal-probability.XXXXXXXX")
cp lean/lean-toolchain "$work/"
cp lean/HardPetalProofs/Geometry/{ReturnGrid,Endpoints,ReturnReal}.lean "$work/"
cp lean/HardPetalProofs/{PairProbability,ProbabilityBound}.lean "$work/"
cp "$source_dir"/{SharpProbability,ExchangeCount,Petaluma}.lean "$work/"
cd "$work"
ln -s "$mathlib" mathlib
cat >lakefile.lean <<'LEAN'
import Lake
open Lake DSL
package PetalCheck
require mathlib from "mathlib"
@[default_target]
lean_lib PetalCheck where
  roots := #[`ReturnGrid, `Endpoints, `ReturnReal, `PairProbability, `ProbabilityBound,
    `SharpProbability, `ExchangeCount, `Petaluma]
LEAN

lean --version
git -C "$MATHLIB4_DIR" rev-parse HEAD
python3 -I - <<'PY'
import json
from pathlib import Path
manifest = json.loads(Path('mathlib/lake-manifest.json').read_text())
packages = [{'name': entry['name'], 'type': 'path', 'inherited': True,
             'configFile': entry['configFile'], 'manifestFile': 'lake-manifest.json',
             'dir': 'mathlib/.lake/packages/'+entry['name']} for entry in manifest['packages']]
packages.append({'name':'mathlib', 'type':'path', 'inherited':False, 'configFile':'lakefile.lean',
                 'manifestFile':'lake-manifest.json', 'dir':'mathlib'})
manifest.update(name='PetalCheck', packages=packages)
Path('lake-manifest.json').write_text(json.dumps(manifest))
PY
lake --no-cache build
echo "$work"
