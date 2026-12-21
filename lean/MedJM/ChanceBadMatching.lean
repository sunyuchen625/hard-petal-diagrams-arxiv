import CoverPaths

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Shield MedJM PetalumaBridge
variable {p : P m} {x y z : H m}

/-- The unordered bad edges are exactly the pairs indexed by the
occurring short flags, with no shared vertex. -/
def BadMatching (p : P m) : Prop :=
  (hits p).card=X p+Y p ∧
  (∀ a∈hits p, a.2≠tip a) ∧
  (∀ a∈hits p, ∀ b∈hits p, a≠b → Disjoint ({a.2,tip a} : Finset _) {b.2,tip b}) ∧
  ∀ x y, (∃ z, blank p x y z) ↔
    ∃ a∈hits p, (a.2=x ∧ tip a=y) ∨ (a.2=y ∧ tip a=x)

theorem matching (a : ¬stray p) (b : ¬overlap p) : BadMatching p := by
  refine ⟨hit_count _,fun i _ => (ends i).1,?_,?_⟩
  · intro i g j f v
    have h : Disjoint (supp j) (supp i) := by
      by_contra e
      exact b ⟨i,hit.mp g,j,mem_filter.mpr ⟨mem_univ _,e⟩,v.symm,hit.mp f⟩
    have u (k : Flag m) : ({k.2,tip k} : Finset _) ⊆ supp k := by
      intro x e
      simp at e
      rcases e with rfl|rfl
      · exact (ends k).2.1
      exact (ends k).2.2
    exact h.symm.mono (u i) (u j)
  intro x y
  have small {i j z} (e : blank p i j z) (v : gap i j≤m+1) :
      ∃ k∈hits p, k.2=i ∧ tip k=j := by
    have l : gap i j≤1 := by
      by_contra! d
      exact a ⟨i,j,z,d,v,blank_iff.mp e⟩
    obtain ⟨k,t,u,f⟩ := tiny e l
    exact ⟨k,hit.mpr f,t,u⟩
  constructor
  · rintro ⟨z,e⟩
    rcases short_arc (mate_ne e.1).1 with l|l
    · obtain ⟨k,t,u⟩ := small e l
      exact ⟨k,t,.inl u⟩
    obtain ⟨k,t,u⟩ := small (reverse e) l
    exact ⟨k,t,.inr u⟩
  rintro ⟨k,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact endpoints _ (hit.mp t)
  obtain ⟨z,d⟩ := endpoints _ (hit.mp t)
  exact ⟨z,reverse d⟩

theorem shift_pair (u : H m) :
    pairedPos (u+z) (u+x) (u+y) ↔ pairedPos z x y := by
  simp [pairedPos, positions_pair,add_assoc]

theorem shift_flags (p : P m) (u : H m) (i : Flag m) :
    event i (p.trans (Equiv.addLeft u)) ↔ event i p := by
  unfold event;split
  · exact shift_pair u
  simp [near,add_assoc]

theorem shift_bad (p : P m) (u : H m) :
    (stray (p.trans (Equiv.addLeft u)) ∨ overlap (p.trans (Equiv.addLeft u))) ↔
      stray p ∨ overlap p := by
  have g (x y z : H m) :
      loose x y z (p.trans (Equiv.addLeft u)) ↔ loose x y z p := by
    simp only [←blank_iff,blank,Match,Equiv.trans_apply,Equiv.coe_addLeft,shift_pair]
  simp only [stray,overlap,extra,g,shift_flags]
end
end PetalProbability.Chance
