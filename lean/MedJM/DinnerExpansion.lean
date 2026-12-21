import DinnerAvoid

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

open Filter Asymptotics

theorem sign (k : ℕ) : z k=(-1:ℝ)^k*w k := by
  rw [z,w,Chance.weight,Chance.weight,←mul_div_assoc,←mul_pow]
  norm_num

theorem magnitude (k : ℕ) (a : ℝ) : |z k*a|=w k*|a| := by
  rw [abs_mul,sign,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (pos _)]

theorem remaining (k : ℕ) (a : n m≤k) :
    |alt m k| ≤ power 7 k/(N m)^3 := by
  have t := positive m
  have v := pos k
  rcases a.eq_or_lt with rfl|r
  · have u : (N m)^5 ≤ ((n m:ℝ)+1)^7 := by
      rw [size]
      exact (pow_le_pow_left₀ t.le (by linarith : N m≤N m+1) 5).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    rw [alt,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (show 0≤moment m (n m) from mean_nn (fun _ => by positivity))]
    apply (last m).trans
    rw [power,le_div_iff₀ (by positivity : 0<(N m)^3),mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left u v.le
  rw [alt,vanish r,mul_zero,abs_zero,power]
  positivity

theorem all_terms (h : 10≤m) (k : ℕ) :
    ‖alt m k-z k*model m k‖ ≤ 22/(N m)^3 * power 7 k := by
  have t := positive m
  have b := pos k
  rw [Real.norm_eq_abs]
  rcases lt_or_ge k (n m) with v|v
  · rw [alt,mass_formula v,←mul_assoc,show (-1:ℝ)^k*Chance.weight 2 k=z k from (sign _).symm,
      ←mul_sub,magnitude]
    exact (mul_le_mul_of_nonneg_left (mass_error v h) b.le).trans_eq (by rw [power];ring)
  refine (abs_sub ..).trans ?_
  rw [magnitude]
  refine (add_le_add (remaining k v) (mul_le_mul_of_nonneg_left
    (model_tail (show M m≤k by unfold M;unfold n at v;omega)) b.le)).trans ?_
  rw [power]
  field_simp
  norm_num

def errorConstant := 22*∑' k, power 7 k

theorem avoid_error (h : 10≤m) :
    |Events.avoid m - Real.exp (-2)*(1-4/N m)| ≤ errorConstant/(N m)^3 := by
  have e := (exact_sum m).sub (model_sum m)
  rw [←e.tsum_eq,←Real.norm_eq_abs]
  have g := (power_sum 7).mul_left (22/(N m)^3)
  have d := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (all_terms h) g
  refine ((norm_tsum_le_tsum_norm d).trans (d.tsum_le_tsum (all_terms h) g)).trans_eq ?_
  rw [tsum_mul_left,errorConstant]
  ring

/-- The circular dinner-table expansion used in Section 5, including
the zero coefficient at order two. -/
theorem dinner :
    (fun m => Events.avoid m-Real.exp (-2)*(1-4/N m)) =O[atTop] (fun m => (N m)⁻¹^3) := by
  refine isBigO_iff.mpr ⟨errorConstant,(eventually_ge_atTop 10).mono ?_⟩
  intro m h
  have t := positive m
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(N m)⁻¹^3),
    inv_pow,←div_eq_mul_inv]
  exact avoid_error h

end
end PetalProbability.Dinner
