import OrbitRare

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

open Asymptotics Filter

theorem frequent : ∀ᶠ m in atTop, c/(2*N m) ≤ Events.loss m := by
  have t : 0<c := Real.exp_pos _
  obtain ⟨n,u⟩ := exists_nat_gt (2*lossError/c)
  refine (eventually_ge_atTop (max n 20)).mono ?_
  intro m b
  obtain ⟨s,k⟩ := max_le_iff.mp b
  have a : 2*lossError/c ≤ N m := by
    unfold N
    have v : (n:ℝ)≤m := by exact_mod_cast s
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have v := pos m
  have w : 1≤N m := by have := big (show 10≤m by omega);linarith
  have l : lossError/(N m)^3 ≤ c/(2*N m) := by
    have r : N m*c≤(N m)^2*c :=
      mul_le_mul_of_nonneg_right (by nlinarith) t.le
    have g : 2*lossError ≤ (N m)^2*c := ((div_le_iff₀ t).mp a).trans r
    field_simp
    linarith
  have y : c/N m ≤ lossTerm m := by
    unfold lossTerm
    rw [mul_add,mul_one_div]
    exact le_add_of_nonneg_right (by positivity)
  linarith [(abs_le.mp (loss_bound k)).1,show c/(2*N m)+c/(2*N m)=c/N m by ring]

/-- Section 5, after Theorem 5.1. Conditioning uses exactly the event A ∩ B.
At every recut of either endpoint all exchanges go to the opposite class. -/
theorem conditional_involution :
    (fun m => simpleLoss m / Events.loss m - 1)
      =O[atTop] (fun m => (N m)⁻¹) := by
  have t : 0<c := Real.exp_pos _
  refine asymptotic (f:=fun m => simpleLoss m / Events.loss m)
    (x:=1) (c:=2*(rare1+rare2)/c) ((frequent.and (eventually_ge_atTop 20)).mono ?_)
  rintro m ⟨a,k⟩
  have v := pos m
  have z : 0<Events.loss m := lt_of_lt_of_le (by positivity) a
  rw [div_sub_one z.ne',abs_div,abs_of_pos z]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) a).trans ?_
  exact (div_le_div_of_nonneg_right (rare k)
    (by positivity : 0≤c/(2*N m))).trans_eq (by field_simp)

end
end PetalProbability.Orbit
