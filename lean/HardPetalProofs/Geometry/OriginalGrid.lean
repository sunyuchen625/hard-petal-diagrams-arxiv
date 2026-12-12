import ReturnGrid
namespace ReturnGrid
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
inductive Step | up | acrossY | down | acrossX deriving DecidableEq
def next (n j : Int) := if j=2*n then 0 else j+1
def row (n j : Int) := if j≤n then 8*j else 8*j-4*(2*n+1)
def gridEdge (n j : Int) (i : Step) : Edge :=
  let x := col n j
  let X := col n (next n j)
  let y := row n j
  let Y := row n (next n j)
  match i with
  | .up => ⟨⟨x,y,0⟩,⟨x,y,1⟩⟩
  | .acrossY => ⟨⟨x,y,1⟩,⟨x,Y,1⟩⟩
  | .down => ⟨⟨x,Y,1⟩,⟨x,Y,0⟩⟩
  | .acrossX => ⟨⟨x,Y,0⟩,⟨X,Y,0⟩⟩
def following (n j : Int) : Step → Int × Step
  | .up => (j,.acrossY)
  | .acrossY => (j,.down)
  | .down => (j,.acrossX)
  | .acrossX => (next n j,.up)
theorem attached (n j : Int) (i : Step) : (gridEdge n j i).b =
    (gridEdge n (following n j i).1 (following n j i).2).a := by cases i <;> rfl
local macro "arithGrid" : tactic => `(tactic|
  (simp [gridEdge,following,next,row,col,inBox,dbl,bt] at *
   repeat' first | (solve | omega) | (split at * <;> simp_all (config := {failIfUnchanged := false}) only [Pt.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_true,true_and, and_false, false_and])
   all_goals omega))
theorem gridNondegenerate (n j : Int) (hn : 1≤n) (hj : 0≤j) (hj' : j≤2*n) (i : Step) :
    (gridEdge n j i).a ≠ (gridEdge n j i).b := by
  cases i <;> (as_aux_lemma => arithGrid)
theorem gridIntersections (n j l : Int) (hn : 1≤n) (hj : 0≤j) (hj' : j≤2*n)
    (hl : 0≤l) (hl' : l≤2*n) (i v : Step) (q : Pt)
    (h : inBox (gridEdge n j i) q) (h' : inBox (gridEdge n l v) q) :
    (j,i)=(l,v) ∨
    following n j i=(l,v) ∧ q=dbl (gridEdge n j i).b ∨
    following n l v=(j,i) ∧ q=dbl (gridEdge n l v).b := by
  cases q with | mk x y z =>
  cases i <;> cases v <;> (as_aux_lemma => arithGrid)
end ReturnGrid
