#!/bin/bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
scratch="${1:?Pass the directory printed by lean/HardPetalProofs/verify.sh}"
mp=$(cd "${MATHLIB4_DIR:?}" && lake env printenv LEAN_PATH)
export LEAN_PATH="$scratch:$PWD/lean/.lake/build/lib/lean:$mp"
git ls-tree -r --name-only "${BASE_TAG:?}" -- lean/HardPetal lean/HardPetal.lean lean/HardPetalProofs |
    sed -n -E 's|^lean/HardPetalProofs/(Geometry/)?([^.]+)\.lean$|\2|p;s|^lean/(HardPetal)(/([^./]+))?\.lean$|\1.\3|p;' |
    sed 's/\.$//' > "$scratch/original-modules"
{
  echo "import Lean"
  sed 's/^/import /' "$scratch/original-modules"
  echo "open Lean Elab Command"
  echo "set_option maxHeartbeats 0"
  echo 'run_cmd do'
  echo '  let env ← getEnv'
  echo '  let mods : List Name := ['
  sed 's/^/    `/;s/$/,/' "$scratch/original-modules"
  cat <<'LEAN'
    ]
  for mod in mods do
    let some i := env.getModuleIdx? mod | throwError "missing {mod}"
    for c in env.header.moduleData[i.toNat]!.constants do
      if let .thmInfo _ := c then
        unless c.name.isInternal do
          let ty := (repr c.type).pretty 1000000
          IO.println s!"TYPE {mod} {c.name} {c.levelParams} {ty.replace "\n" " "}"
LEAN
} > "$scratch/Types.lean"
(cd lean && lean -j1 "$scratch/Types.lean") > "$scratch/types.log"
python3 -I - "$scratch" <<'PY'
import hashlib
from pathlib import Path
import re
import sys
root=Path(sys.argv[1])
types = [s for s in (root/'types.log').read_text().splitlines() if s.startswith('TYPE ')]
assert types
normalized = '\n'.join(sorted(re.sub(r"(Lean.Expr.forallE +\x60)_(hn|hh|hk|hr|hr'|ht) ",r"\1\2 ",s)
                              for s in types))+'\n'
(root/'canonical-types').write_text(normalized)
print('Modules',len((root/'original-modules').read_text().splitlines()))
print('Noninternal theorems',len(types))
print('Types SHA-256',hashlib.sha256(normalized.encode()).hexdigest())
PY
