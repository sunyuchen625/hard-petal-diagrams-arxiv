import DinnerFirst

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {k l : ℕ}

theorem positive (m : ℕ) : 0<N m := by unfold N;positivity

theorem triple_sum (m : ℕ) (F : ℕ → ℝ) (a : ∀ i, 0≤F i) :
    (∑ T∈arrays m 3, F (endsOf T).card) ≤
      N m^3*F 6 + N m^2*F 5 + N m*F 4 := by
  have g (T) (b : T∈arrays m 3) :
      F (endsOf T).card ≤ F 6 + ((runs T).card.choose 1:ℝ)*F 5 +
        ((runs T).card.choose 2:ℝ)*F 4 := by
    have l := member.mp b
    have e := runs_lt (show T.card<n m by unfold n;omega) (by omega)
    have v := ends_size T
    rcases (show (runs T).card=0 ∨ (runs T).card=1 ∨ (runs T).card=2 by omega) with r|r|r
    · simp [r,show (endsOf T).card=6 by omega]
    · rw [r,show (endsOf T).card=5 by omega]
      norm_num [Nat.choose]
      linarith [a 6]
    rw [r,show (endsOf T).card=4 by omega]
    norm_num [Nat.choose]
    linarith [a 5,a 6]
  refine (sum_le_sum g).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,array_card,←sum_mul,←sum_mul,
    ←raw,←raw,marked3,double3]
  have b : N m*(N m-2) ≤ N m^2 := by nlinarith [positive m]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (triple_count _) (a _))
    (mul_le_mul_of_nonneg_right b (a _))) le_rfl

theorem fall_le (k j : ℕ) : fall k j≤(k:ℝ)^j := by
  unfold fall
  norm_cast
  induction j with
  | zero => simp
  | succ j h =>
    rw [Nat.descFactorial_succ,pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le ..) h

theorem fall_lower (g : 10≤m) (d : l≤6) :
    (N m/2)^l ≤ fall (n m) l := by
  induction l with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by unfold n;omega),size,pow_succ']
    have e : (j:ℝ)≤6 := by exact_mod_cast (show j≤6 by omega)
    have z := positive m
    exact mul_le_mul (by linarith [big g]) (ih (by omega)) (by positivity) (by linarith [big g])

theorem frac_le (g : 10≤m) (k : ℕ) (d : l≤6) :
    percent m k l≤2^l*((k:ℝ)+1)^6/(N m)^l := by
  have t := positive m
  have e : 0<(N m/2)^l := by positivity
  have a : fall k l ≤ ((k:ℝ)+1)^6 := by
    apply (fall_le k l).trans
    refine (pow_le_pow_left₀ (by positivity) (by linarith : (k:ℝ)≤k+1) l).trans ?_
    exact pow_le_pow_right₀ (by simp) d
  refine ((div_le_div_of_nonneg_right a (e.le.trans (fall_lower g d))).trans
    (div_le_div_of_nonneg_left (by positivity) e (fall_lower g d))).trans_eq ?_
  rw [div_pow]
  field_simp

theorem third (h : k≤n m) (g : 10≤m) :
    momentRuns m k 3 ≤ 112*((k:ℝ)+1)^6/(N m)^3 := by
  have t := positive m
  rw [probability_runs h]
  apply (triple_sum m (percent m k) (fun i => by unfold percent fall;positivity)).trans
  have v (l : ℕ) (e : l≤6) (j : ℕ) :=
    mul_le_mul_of_nonneg_left (frac_le g k e) (pow_nonneg t.le j)
  refine (add_le_add (add_le_add (v 6 le_rfl 3) (v 5 (by omega) 2))
    (by simpa only [pow_one] using v 4 (by omega) 1)).trans_eq ?_
  field_simp
  ring

end
end PetalProbability.Dinner
