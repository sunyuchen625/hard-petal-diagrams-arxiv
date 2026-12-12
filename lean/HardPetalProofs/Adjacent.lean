import PolygonEdges
namespace PetalProjection
open ReturnGrid
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
local macro "doneArith" : tactic => `(tactic|
  (simp (disch := omega) [ite_eq_left,ite_eq_right, *,prev,next,valid,edge,xy,layout,Layout.u,Layout.top,Layout.X,Layout.Y,col]
   all_goals (repeat' first | (solve | omega) | split at *) <;> omega))
theorem neighbors {k : Int} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i) :
    let l := layout k b
    valid b l (prev b l i) ∧ valid b l (next b l i) ∧
    next b l (prev b l i)=i ∧ prev b l (next b l i)=i ∧
    xy (edge b l (prev b l i)).b = xy (edge b l i).a := by
  cases i with
  | av j =>
    cases b
    · simp [valid,layout] at hi; by_cases hz : j=0 <;> by_cases hn : j+1<2*k <;> doneArith
    · simp [valid,layout] at hi; by_cases hz : j=0 <;> by_cases hn : j+1<2*k+1 <;> doneArith
  | ah j =>
    cases b
    · simp [valid,layout] at hi; by_cases hz : j=0 <;> by_cases hn : j+1<2*k <;> doneArith
    · simp [valid,layout] at hi; by_cases hz : j=0 <;> by_cases hn : j+1<2*k+1 <;> doneArith
  | topOld => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | topArm => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | outerOne => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | toeOne => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | lowerArm => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | neckOne => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | bh j =>
    cases b
    · simp [valid,layout] at hi; by_cases hz : j=0 <;> by_cases hn : j+1<2*k <;> doneArith
    · simp [valid,layout] at hi; by_cases hz : j=0 <;> by_cases hn : j+1<2*k+1 <;> doneArith
  | bv j =>
    cases b
    · simp [valid,layout] at hi; by_cases hz : j=0 <;> by_cases hn : j+1<2*k <;> doneArith
    · simp [valid,layout] at hi; by_cases hz : j=0 <;> by_cases hn : j+1<2*k+1 <;> doneArith
  | neckTwo => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | upperArm => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | toeTwo => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | outerTwo => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | floorRight => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
  | floorLeft => cases b <;> (as_aux_lemma => simp [valid] at hi <;> doneArith)
end PetalProjection
