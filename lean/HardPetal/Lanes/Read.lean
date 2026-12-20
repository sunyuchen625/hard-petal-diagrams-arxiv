import Lean
import HardPetal.Lanes.Rows

/-! Only data is elaborated from the hint files. The grammar produces
closed terms built from natural literals and the listed constructors.
No expression, name, type, or proof is deserialized from a file. -/
namespace HardPetal.Lanes
structure Hint where
  use : Nat
  tr : Route
  a : Dig
  b : Dig
  c : Dig

namespace Reader
open Lean Elab Term

private def bytes (d : ByteArray) (pos : Nat) : Nat → Nat
  | 0 => 0
  | 1 => d[pos]!.toNat
  | n+2 =>
    let m := (n+2)/2
    bytes d pos m + (bytes d (pos+m) (n+2-m) <<< (8*m))
termination_by n => n
decreasing_by all_goals omega

private abbrev Input := StateT Nat TermElabM
private def take (d : ByteArray) (n : Nat) : Input Nat := do
  let pos ← get
  if pos+n>d.size then throwError "truncated lane data"
  set (pos+n)
  return bytes d pos n

private def readBits (d : ByteArray) : Input Expr := do
  return mkRawNatLit (← take d (← take d 4))

private def items (d : ByteArray) (ty : Expr) (item : Input Expr) : Input Expr := do
  let n ← take d 4
  if n>4096 then throwError "excessive list length"
  let mut xs : Array Expr := #[]
  for _ in [:n] do xs := xs.push (← item)
  return xs.foldr (fun a b => mkApp3 (mkConst ``List.cons [.zero]) ty a b)
    (mkApp (mkConst ``List.nil [.zero]) ty)

private def dg (d : ByteArray) := items d (mkConst ``Nat) (readBits d)
private def steps (d : ByteArray) := items d (mkConst ``Switch) do
  let tag ← take d 4
  let n ← take d 4
  if tag>2 || n>1048576 then throwError "invalid shift"
  let op := if tag=0 then ``Switch.right else if tag=1 then ``Switch.left else ``Switch.swap
  return mkApp2 (mkConst op) (mkRawNatLit n) (← readBits d)

private def table (d : ByteArray) : Input Expr := do
  let n ← take d 4
  let xs ← items d (mkConst ``Dig) (dg d)
  return mkApp3 (mkConst ``Table.mk) (mkRawNatLit n) xs (← dg d)

private def queries (d : ByteArray) := items d (mkConst ``Hint) do
  return mkApp5 (mkConst ``Hint.mk) (← readBits d) (← steps d) (← dg d) (← dg d) (← dg d)

private def decode (name : String) (p : ByteArray → Input Expr) : TermElabM Expr := do
  let base := (← IO.getEnv "PETAL_HINTS").getD ".lake/build/petal"
  if name.contains '/' || !name.endsWith ".bin" then throwError "bad file name"
  let d ← IO.FS.readBinFile (System.FilePath.mk base / name)
  let (e,i) ← (p d).run 0
  unless i=d.size do throwError "trailing data"
  return e

elab "laneTable% " n:str : term => decode n.getString table
elab "laneHints% " n:str : term => decode n.getString queries
elab "laneRoute% " n:str : term => decode n.getString steps
end Reader
end HardPetal.Lanes
