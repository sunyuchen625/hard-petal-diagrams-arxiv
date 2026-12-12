import PairFacts
import Mathlib.Data.Fintype.Card
namespace PetalProjection
open ReturnGrid
set_option linter.unusedSimpArgs false
def labelPair (b : Branch) (k r : Int) : Tag × Tag :=
  if r=2*k then (.outerOne,.upperArm)
  else match b with
  | .plus => if r=2*k-1 then (.av (2*k-1),.upperArm)
             else if r%2=0 then (.av (r+1),.bh (r+1)) else (.bv r,.ah r)
  | .minus => if r%2=0 then (.bv r,.ah r) else (.av r,.bh r)
def rank (b : Branch) (k : Int) (p : Tag × Tag) : Int :=
  match p with
  | (.outerOne,.upperArm) => 2*k
  | (.av _,.upperArm) => 2*k-1
  | (.av j,.bh _) => if b=.plus then j-1 else j
  | (.bv j,.ah _) => j
  | _ => -1
def actual (k : Int) (b : Branch) (p : Tag × Tag) :=
  let l := layout k b
  valid b l p.1 ∧ valid b l p.2 ∧ crosses (edge b l p.1) (edge b l p.2)
theorem actual_iff {k : Int} (hk : 1≤k) (b : Branch) (v h : Tag) :
    actual k b (v,h) ↔ valid b (layout k b) v ∧ valid b (layout k b) h ∧ listed b (layout k b) v h := by
  constructor
  · rintro ⟨hv,hh,c⟩
    exact ⟨hv,hh,((pairFacts hk b v h hv hh).2.2.1).mp c⟩
  · rintro ⟨hv,hh,c⟩
    exact ⟨hv,hh,((pairFacts hk b v h hv hh).2.2.1).mpr c⟩
local macro "labels" : tactic => `(tactic|
  (simp (disch := omega) [labelPair,rank,listed,valid,layout,ite_eq_left,ite_eq_right, *] at *
   repeat' first | (solve | omega) | (split at * <;> simp_all (config := {failIfUnchanged := false}) only [rank,listed,valid,layout,Tag.av.injEq,Tag.bv.injEq,Tag.ah.injEq,Tag.bh.injEq, Prod.mk.injEq,reduceCtorEq])
   all_goals omega))
theorem labelSpec {k r : Int} (hk : 1≤k) (hr : 0≤r) (hu : r≤2*k) (b : Branch) :
    actual k b (labelPair b k r) ∧ rank b k (labelPair b k r)=r := by
  cases b <;> by_cases h₁ : r=2*k <;> by_cases h₂ : r=2*k-1 <;> by_cases h₃ : r%2=0 <;>
    simp only [labelPair,h₁,h₂,h₃,↓reduceIte,actual_iff hk] <;> labels
theorem rankSpec {k : Int} (hk : 1≤k) (b : Branch) (p : Tag×Tag) (hp : actual k b p) :
    0≤rank b k p ∧ rank b k p≤2*k ∧ labelPair b k (rank b k p)=p := by
  rcases p with ⟨v,h⟩
  have ⟨hv,hh,hc⟩ := (actual_iff hk b v h).mp hp
  clear hp
  cases v <;> cases h <;> cases b <;> simp_all [valid,layout,listed]
  all_goals subst_vars
  all_goals labels

def Crossing (b : Branch) (k : Nat) := {p : Tag×Tag // actual (k:Int) b p}
def indexEquiv (k : Nat) (hk : 1≤k) (b : Branch) : Fin (2*k+1) ≃ Crossing b k where
  toFun r := ⟨labelPair b k (r.val:Int),(labelSpec (k:=(k:Int)) (r:=(r.val:Int)) (by omega) (by omega) (by omega) b).1⟩
  invFun p := ⟨(rank b k p.val).toNat,by have h:=rankSpec (k:=(k:Int)) (by omega) b p.val p.property; omega⟩
  left_inv r := by
    apply Fin.ext
    have h := (labelSpec (k:=(k:Int)) (r:=(r.val:Int)) (by omega) (by omega) (by omega) b).2
    simp [h]
  right_inv p := by
    apply Subtype.ext
    have h := rankSpec (k:=(k:Int)) (by omega) b p.val p.property
    simp [Int.toNat_of_nonneg h.1,h.2.2]

end PetalProjection
