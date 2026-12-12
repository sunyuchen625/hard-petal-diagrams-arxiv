import CrossingLabels
import ReturnReal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace PetalProjection
open ReturnGrid
def firstArc : Tag → Bool
  | .av _ | .ah _ | .topOld | .topArm | .outerOne | .toeOne | .lowerArm | .neckOne => true
  | _ => false
def firstOver (v h : Tag) (b : Branch) (l : Layout) :=
  if (edge b l v).a.z>(edge b l h).a.z then firstArc v else firstArc h
def labelPoint (b : Branch) (k r : Int) : XY :=
  let p := labelPair b k r
  crossesAt (edge b (layout k b) p.1) (edge b (layout k b) p.2)
def orientedDet (v h : Edge) : Int :=
  let d := (v.b.y-v.a.y)*(h.b.x-h.a.x)
  if v.a.z>h.a.z then -d else d
theorem signDet {v h : Edge} (hc : crosses v h) :
    (0<orientedDet v h ↔ crossSign v h=1) ∧ (orientedDet v h<0 ↔ crossSign v h= -1) := by
  have vy : v.a.y ≠ v.b.y := by have g:=hc.2.2.2; unfold strictBt at g; omega
  have hx : h.a.x ≠ h.b.x := by have g:=hc.2.2.1; unfold strictBt at g; omega
  by_cases u : v.a.y<v.b.y <;> by_cases t : h.a.x<h.b.x <;> by_cases z : v.a.z>h.a.z <;>
    simp [orientedDet,crossSign,u,t,z,mul_pos_iff,mul_neg_iff] <;> omega
set_option linter.unusedSimpArgs false
local macro "labelArith" : tactic => `(tactic|
  (simp (disch := omega) [ite_eq_left,ite_eq_right, *,labelPoint,labelPair,crossesAt,firstOver,firstArc,edge,layout,Layout.u,Layout.top,Layout.X,Layout.Y,col] at *
   all_goals (repeat' first | (solve | omega) | split at *) <;> omega))
theorem crossingRole {k r : Int} (_hk : 1≤k) (_hr : 0≤r) (_hr' : r≤2*k) (b : Branch) :
    let p := labelPair b k r
    (firstOver p.1 p.2 b (layout k b)=true ↔ r%2=(if b=.plus then 0 else 1)) := by
  cases b <;> by_cases a : r=2*k <;> by_cases c : r=2*k-1 <;> by_cases d : r%2=0 <;> labelArith
theorem pointOrder {k r s : Int} (hk : 1≤k) (hr : 0≤r) (hrs : r<s) (hs : s≤2*k) (b : Branch) :
    let p := labelPoint b k r; let q := labelPoint b k s
    p.2<q.2 ∨ (p.2=q.2 ∧ p.1<q.1) := by
  cases b <;> by_cases ar : r=2*k <;> by_cases as' : s=2*k <;>
    by_cases cr : r=2*k-1 <;> by_cases cs : s=2*k-1 <;>
    by_cases dr : r%2=0 <;> by_cases ds : s%2=0 <;> (as_aux_lemma => labelArith)
theorem pointInjective {k : ℤ} (hk : 1≤k) (b : Branch) : Set.InjOn (labelPoint b k) (Set.Icc 0 (2*k)) := by
  intro r hr s hs H
  rcases lt_trichotomy r s with h|h|h
  · have g := pointOrder hk hr.1 h hs.2 b; dsimp only at g; rw [H] at g; omega
  · exact h
  · have g := pointOrder hk hs.1 h hr.2 b; dsimp only at g; rw [H] at g; omega
theorem counted (k : Nat) (hk : 1≤k) (b : Branch) :
    Nat.card (Crossing b k)=2*k+1 := by
  rw [Nat.card_congr (indexEquiv k hk b).symm, Nat.card_fin]
theorem signedCount (k : Nat) (hk : 1≤k) (b : Branch) :
    (∑ r : Fin (2*k+1), let p := (indexEquiv k hk b r).val
     crossSign (edge b (layout k b) p.1) (edge b (layout k b) p.2)) =
     (2*(k:Int)+1)*signFor b := by
  have C (r : Fin (2*k+1)) :
      let e := indexEquiv k hk b r; let p := e.val
      crossSign (edge b (layout k b) p.1) (edge b (layout k b) p.2)=signFor b := by
    let p := indexEquiv k hk b r
    have a := p.property
    exact ((pairFacts (k:=(k:ℤ)) (by omega) b p.val.1 p.val.2 a.1 a.2.1).2.2.2 a.2.2).2
  simp only [C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
end PetalProjection
