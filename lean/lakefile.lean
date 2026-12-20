import Lake
open Lake DSL

package «HardPetal» where
  version := v!"0.1.0"

@[default_target]
lean_lib «HardPetal» where
  roots := #[`HardPetal]
  -- Limit Lean's per-file worker pool even on large shared hosts.
  moreLeanArgs := #["-j1"]
