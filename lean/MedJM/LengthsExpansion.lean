import LengthsBound

namespace PetalProbability.Lengths
open Finset Chance Local Marks Series
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

open Asymptotics Filter

theorem avoid_iff (p : P m) : gapFree p.symm ↔ clear p := (gap_free p).trans (clean p).symm
theorem gap_iff (p : P m) : gapFree p ↔ clear p := by
  simpa only [Equiv.symm_symm,reverse_clear] using avoid_iff p.symm

theorem cyclic_loss (m : ℕ) :
    Events.loss m=Pr (m:=m) (fun p => clear p ∧ hasExchange p.symm) := by
  have e := cyclic (m:=m) (fun p => gapFree p ∧ hasExchange p) (fun p y =>
    and_congr (PetalProbability.Match.shift_A p y) (PetalProbability.Match.shift_B p y))
  simp only [avoid_iff] at e
  exact e

theorem amount (h : 20≤m) :
    |Events.loss m-marked m| ≤ upperLimit/(N m)^3 := by
  rw [cyclic_loss,marked]
  refine (exceptions (E:=large) ?_).trans (large_cost h)
  exact fun p b => ⟨fun a => ⟨a.1,(classify a.1 a.2).resolve_right b⟩,
    fun a => ⟨a.1,exchange a.2⟩⟩

def lossError := upperLimit+(737000008+Dinner.errorConstant)
def rigidTerm (m : ℕ) := c*(1-5/N m-3/(2*(N m)^2))

theorem loss_bound (h : 20≤m) :
    |Events.loss m-lossTerm m| ≤ lossError/(N m)^3 :=
  (tri (amount h) (short_order h)).trans_eq (by rw [lossError,←add_div])

theorem rigid_bound (h : 20≤m) :
    |Events.rigid m-rigidTerm m| ≤ (Dinner.errorConstant+lossError)/(N m)^3 := by
  have e := Events.loss_eq m
  have d := Dinner.avoid_error (show 10≤m by omega)
  have v := loss_bound h
  have y := abs_sub (Events.avoid m-c*(1-4/N m)) (Events.loss m-lossTerm m)
  rw [show Events.avoid m-c*(1-4/N m)-(Events.loss m-lossTerm m)=
    Events.rigid m-rigidTerm m by rw [e,rigidTerm,lossTerm];ring] at y
  exact y.trans ((add_le_add d v).trans_eq (by rw [add_div]))

def thirdOrder (f g : ℕ → ℝ) :=
  (fun m => f m-g m) =O[atTop] (fun m => (N m)⁻¹^3)
theorem third_order {f g : ℕ → ℝ} {K : ℝ} (b : ∀ {m}, 20≤m → |f m-g m|≤K/(N m)^3) :
    thirdOrder f g := by
  refine isBigO_iff.mpr ⟨K,(eventually_ge_atTop 20).mono ?_⟩
  intro m h
  have t := pos m
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(N m)⁻¹^3),
    inv_pow,←div_eq_mul_inv]
  exact b h

/-- Section 5, first two expansions, for the original uniform cyclic words. -/
theorem theorem51_AB :
    (fun m => Events.loss m-Real.exp (-2)*(1/N m+3/(2*(N m)^2)))
      =O[atTop] (fun m => (N m)⁻¹^3) :=
  third_order (f:=Events.loss) (g:=lossTerm) loss_bound

theorem theorem51_R :
    (fun m => Events.rigid m-Real.exp (-2)*(1-5/N m-3/(2*(N m)^2)))
      =O[atTop] (fun m => (N m)⁻¹^3) :=
  third_order (f:=Events.rigid) (g:=rigidTerm) rigid_bound

end
end PetalProbability.Lengths
