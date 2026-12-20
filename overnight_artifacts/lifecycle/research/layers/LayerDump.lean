import HardPetal.FigureEightLayers

/- Read the actual five hash sets, without canonicalizing the words.
   This executable is independent of all proof steps and is not imported
   by the formal library. Each line contains the layer and one letter per
   height. The order of its lines is immaterial. -/
open HardPetal.FigureEight.Layers

def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "expected a file path")
  let h ← IO.FS.Handle.mk name .write
  let mut total := 0
  for (s,i) in [s₀,s₁,s₂,s₃,s₄].zipIdx do
    let mut count := 0
    for p in s.toList do
      if p.any (fun x => decide (x ≥ 13)) then
        throw (IO.userError "out-of-range symbol")
      let symbols := String.ofList (p.map fun x => Char.ofNat (65 + x))
      h.putStrLn s!"{i} {symbols}"
      count := count + 1
    h.flush
    if count != s.size then throw (IO.userError "size mismatch")
    IO.println s!"Lean layer {i}: {count}"
    total := total + count
  if total != 934491 then throw (IO.userError "bad total")
  IO.println s!"Lean total: {total}"
