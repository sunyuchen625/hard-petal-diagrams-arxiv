import FlowDirect

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

open HardPetal.Block HardPetal.Chords

structure Shield (V : P m → Prop) : Prop where
  good : ∀ p, V p → clear p
  bound : ∀ p, V p → ¬large p
  closed : ∀ p q, V p → Jump p q → V q

variable {V : P m → Prop}

theorem Shield.path (t : Shield V) {u v : Word} {B : ℕ} (a : ReachableBounded B u v)
    (k : V p) (r : Recut (word p) u) (b : B<u.length+2) : v.length=u.length := by
  induction a generalizing p with
  | refl => rfl
  | step u w v _ e a ih =>
    have z := Flow.valid p
    have l := r.petal z
    cases e with
    | cyclic c =>
      exact (ih k (r.cut c) (by rw [←cyclicEq_length c];exact b)).trans (cyclicEq_length c).symm
    | rot => exact (ih k r.turn (by simpa using b)).trans (rotHeight_length _)
    | sym => exact (ih k r.flip (by simpa using b)).trans (symWord_length _)
    | tMinus d =>
      exact ((gapFree_iff_noOrbitTMinus _).mp ((avoid_iff p).mpr (t.good p k))
        u ((recut_iff_orbit z).mp r) w d).elim
    | tPlus d =>
      obtain ⟨i,j,y,h,_,rfl⟩ := d
      have := a.head_le
      have := tPlusAt_length u i j y h
      omega
    | xMove d =>
      obtain ⟨q,h,c⟩ := recut_transport l (fromX l d) (inverse z r)
      obtain ⟨s,y,rfl⟩ := Flow.classify c (t.good _ k) (t.bound _ k)
      have f := xMoveAtZero_length d
      have g := inverse (StepM.preserves_isPetalWord l (.xMove d)) h
      exact (ih (t.closed _ _ k y) g (by rw [f];exact b)).trans f

theorem Shield.safe (t : Shield V) (k : V p) : stable p :=
  fun _ r => (t.path r k (.refl _) (by omega)).ge

def conflict (p : P m) := ∃ x y, x≠y ∧ ¬far x y ∧ mark x p ∧ mark y p
def companion (p : P m) := ∃ x y, x≠y ∧ triple x p ∧ mark y p
def exception (p : P m) := large p ∨ conflict p ∨ multi p ∨ companion p

theorem only_two (k : ¬exception p) (e : mark x p) (w : mark y p) (v : mark z p)
    (a : x≠y) : z=x ∨ z=y := by
  by_contra! f
  have r : ({x,y,z}:Finset (H m))⊆Series.active p := by
    simp [insert_subset_iff,Series.member,e,w,v]
  have n : ({x,y,z}:Finset (H m)).card=3 := by simp [a,f.1.symm,f.2.symm]
  exact k (.inr (.inr (.inl (show multi p from n.ge.trans (card_le_card r)))))

end
end PetalProbability.Orbit
