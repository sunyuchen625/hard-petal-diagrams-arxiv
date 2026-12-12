import CrossingSigns
namespace PetalProjection
open ReturnGrid
def serialA (l : Layout) : Tag → Int
  | .av j => 2*j
  | .ah j => 2*j+1
  | .outerOne => 2*l.n+3
  | _ => -1
def serialB (l : Layout) : Tag → Int
  | .bh j => 2*j
  | .bv j => 2*j+1
  | .upperArm => 2*l.n+2
  | _ => -1
def visit (first : Bool) (b : Branch) (k r : Int) : XY :=
  let l := layout k b
  let (v,h) := labelPair b k r
  let tag := if firstArc v=first then v else h
  let q := labelPoint b k r
  let e := edge b l tag
  (if first then serialA l tag else serialB l tag, |q.1-e.a.x|+|q.2-e.a.y|)
def earlier (p q : XY) := p.1<q.1 ∨ (p.1=q.1 ∧ p.2<q.2)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
local macro "visits" : tactic => `(tactic|
  (simp (disch := omega) [ite_eq_left,ite_eq_right, *,abs_eq_max_neg,earlier,visit,serialA,serialB,labelPoint,labelPair,crossesAt,firstArc,edge,layout,Layout.u,Layout.top,Layout.X,Layout.Y,col] at *
   all_goals (repeat' first | (solve | omega) | split at *) <;> omega))
theorem visitOrder {k r s : Int} (hk : 1≤k) (hr : 0≤r) (hrs : r<s) (hs : s≤2*k) (b : Branch) (first : Bool) :
    earlier (visit first b k r) (visit first b k s) := by
  cases first <;> cases b <;> by_cases ar : r=2*k <;> by_cases as' : s=2*k <;>
    by_cases cr : r=2*k-1 <;> by_cases cs : s=2*k-1 <;>
    by_cases dr : r%2=0 <;> by_cases ds : s%2=0 <;> (as_aux_lemma => first | omega | visits)
end PetalProjection
