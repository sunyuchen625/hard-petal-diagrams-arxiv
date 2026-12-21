import OrbitSwitch

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem crowded_cost (h : 20≤m) :
    Pr (m:=m) crowded ≤256/(N m)^2 := by
  have v := pos m
  let F := fun p (x y : H m) => x≠y ∧ mark x p ∧ mark y p
  have e (x y) : Pr (fun p => F p x y) ≤ scale m 4 := by
    by_cases d : x=y
    · exact le_const (scale_pos ..).le fun p _ => by
        rw [no (fun k => k.1 d)];exact (scale_pos ..).le
    exact (Series.le (fun _ t => t.2)).trans (Marks.together h d)
  exact (all_heights (fun p x => ∃ y, F p x y) (fun x => all_heights
    (fun p y => F p x y) (e x))).trans_eq (by unfold scale;field_simp;ring)

theorem nested_cost (h : 20≤m) :
    Pr (m:=m) nestedHere ≤64/(N m)^2 := by
  have v := pos m
  exact (all_heights (fun p x => triple x p)
    (fun x => (three x).cost h (by decide))).trans_eq (by unfold scale;field_simp;ring)

def rare1 := 320+6*c
def rare2 := upperLimit+2*(2*K+4096)+error
theorem unusual_cost (h : 20≤m) :
    Pr (m:=m) unusual ≤ (rare1+rare2)/(N m)^2 := by
  have b := (abs_le.mp (exit_expansion h)).2
  rw [exits] at b
  have x := (solo m).trans (mul_le_mul_of_nonneg_left (toll_bound h) (by norm_num))
  have z := pos m
  have l : rare2/(N m)^3≤rare2/(N m)^2 := by
    apply div_le_div_of_nonneg_left _ (by positivity)
    · exact pow_le_pow_right₀ (by have := big (show 10≤m by omega);linarith) (by decide)
    unfold rare2 error overhead K upperLimit
    positivity
  refine (orPr ..).trans (le_trans (add_le_add (large_cost h) ((orPr ..).trans
    (add_le_add (crowded_cost h) ((orPr ..).trans (add_le_add (nested_cost h)
      ((orPr ..).trans (add_le_add x (sub_le_iff_le_add.mp b)))))))) ?_)
  rw [add_div rare1 rare2];apply le_trans _ (add_le_add le_rfl l)
  rw [rare1,rare2];exact le_of_eq (by ring)


def simpleLoss (m : ℕ) :=
  Events.prob (m:=m) fun p => (Events.A p ∧ Events.B p) ∧ involution (toWord p.val)

/-- The probability excluded in the last paragraph of the exchange analysis
in the supplement, with the same cyclic normalization as Theorem 5.1. -/
theorem rare (h : 20≤m) :
    |simpleLoss m-Events.loss m|≤(rare1+rare2)/(N m)^2 := by
  have z := cyclic (m:=m) (fun p => (gapFree p ∧ hasExchange p) ∧ involution (toWord p)) (by
    intro p y
    refine and_congr (and_congr (PetalProbability.Match.shift_A p y)
      (PetalProbability.Match.shift_B p y)) ?_
    have a := HardPetal.Chords.Recut.cut (.refl _) (Chance.cut p y)
    have b := HardPetal.Chords.Recut.cut (.refl _) (cyclicEq_symm (Chance.cut p y))
    exact ⟨move_base b a,move_base a b⟩)
  simp only [avoid_iff] at z
  change simpleLoss m=_ at z
  rw [z,cyclic_loss]
  exact (exceptions (E:=unusual) (fun p u => ⟨And.left,fun v =>
    ⟨v,typical h u v.1 v.2⟩⟩)).trans (unusual_cost h)

end
end PetalProbability.Orbit
