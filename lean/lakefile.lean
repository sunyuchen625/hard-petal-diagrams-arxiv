import Lake
open Lake DSL

package «HardPetal» where
  version := v!"0.1.0"

-- Generate only data. Each decoded fact used in the proof is separately
-- checked by the Lean kernel. No library is linked to Lean.
target petalHints pkg : System.FilePath := do
  let src := pkg.dir / "cert"
  let cpp ← inputTextFile (src / "build.cpp")
  let hpp ← inputTextFile (src / "route.hpp")
  let out := pkg.buildDir / "petal"
  let exe := pkg.buildDir / "petal-gen"
  buildFileAfterDep (out / "complete") (cpp.mix hpp) fun _ => do
    let cxx := (← IO.getEnv "CXX").getD "c++"
    IO.FS.createDirAll out
    proc {cmd := cxx, args := #["-std=c++17", "-O2", (src / "build.cpp").toString, "-o", exe.toString]}
    proc {cmd := exe.toString, args := #[out.toString]}
    IO.FS.writeFile (out / "complete") "S1\n"

@[default_target]
lean_lib «HardPetal» where
  roots := #[`HardPetal]
  needs := #[petalHints]
  -- Limit Lean's per-file worker pool even on large shared hosts.
  moreLeanArgs := #["-j1"]
