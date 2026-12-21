import ChanceBadMatching

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Shield MedJM PetalumaBridge

def exceptionalSet (p : Events.Sample m) := stray p.val.symm ∨ overlap p.val.symm

theorem exceptional_prob (a : 10≤m) : Events.prob (m:=m) exceptionalSet ≤ 992/N m := by
  let f (p : P m) := stray p.symm ∨ overlap p.symm
  have e : Events.prob (m:=m) exceptionalSet=Pr (m:=m) (fun p => stray p ∨ overlap p) := by
    exact cyclic f (fun p u => shift_bad p.symm (-u))
  exact e.le.trans (exceptional a)

/-- One exceptional set in the uniform cyclic sample works
simultaneously for the matching, the cover and the event C. -/
theorem outside {p : Events.Sample m} (d : ¬exceptionalSet p) :
    let q := p.val.symm
    BadMatching q ∧ Events.h p=max 1 (X q+Y q) ∧
    (Events.C p ↔ X q=0 ∧ Y q=0) ∧
    ((Events.noDescent p ∧ Events.h p=1) ↔ X q=0 ∧ Y q≤1) := by
  have a : ¬stray p.val.symm := mt Or.inl d
  have b : ¬overlap p.val.symm := mt Or.inr d
  refine ⟨matching a b,Events.max_h p a b,compare_none a,?_⟩
  rw [←Events.d_path, Events.h_one]
  have k : Events.D p ∧ Events.H p ↔ Events.A p ∧ Events.H p :=
    ⟨fun v => ⟨Events.d_a v.1,v.2⟩,fun v => ⟨(Events.h_iff v.2).mpr v.1,v.2⟩⟩
  exact k.trans (compare_cover a b)
end
end PetalProbability.Chance
