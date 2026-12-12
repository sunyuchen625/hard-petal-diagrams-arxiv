#!/bin/bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
scratch="${1:?Pass the directory printed by lean/HardPetalProofs/verify.sh}"
mp=$(cd "${MATHLIB4_DIR:?}" && lake env printenv LEAN_PATH)
export LEAN_PATH="$scratch:$PWD/lean/.lake/build/lib/lean:$mp"
cd lean
{
  echo "import Lean"
  echo "import HardPetal"
  for f in HardPetalProofs/{,Geometry/}*.lean; do
    unit=$(basename "$f" .lean)
    echo "import $unit"
  done
  echo "open Lean Elab Command"
  echo "set_option maxHeartbeats 0"
  echo 'run_cmd do'
  echo '  let env ← getEnv'
  echo '  let mods : List Name := ['
  for f in HardPetal/*.lean; do printf '    `HardPetal.%s,\n' "$(basename "$f" .lean)"; done
  for f in HardPetalProofs/{,Geometry/}*.lean; do printf '    `%s,\n' "$(basename "$f" .lean)"; done
  cat <<'LEAN'
    `HardPetal]
  for mod in mods do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    let decls := env.header.moduleData[i.toNat]!.constants
    IO.println s!"MODULE {mod}"
    for c in decls do
      if let .axiomInfo _ := c then IO.println s!"AXIOM {c.name}"
      if let .thmInfo _ := c then
        let deps ← collectAxioms c.name
        IO.println s!"THM {c.name} {deps.qsort Name.lt}"
        unless c.name.isInternal do
          let id := mkIdent c.name
          elabCommand (← `(#print axioms $id))
LEAN
} > "$scratch/AllAxioms.lean"
lean -j1 "$scratch/AllAxioms.lean"
