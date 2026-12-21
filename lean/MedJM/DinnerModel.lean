import DinnerBinomial

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {k j : ℕ}

def linear (k : ℕ) := fall k 1-fall k 2/2
def square (k : ℕ) := linear k-fall k 3/4+fall k 4/8
def model (m k : ℕ) := 1+linear k/N m+square k/(N m)^2

theorem fall_mul (k j : ℕ) :
    (k:ℝ)*fall k j = fall k (j+1)+j*fall k j := by
  unfold fall
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt j k with a|a
  · rw [Nat.cast_sub a];ring
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr a]

theorem model_split (m k : ℕ) :
    (1-k/N m)*model m k =
      1-fall k 2/2*(1/N m+1/(N m)^2)+(fall k 3+fall k 4/2)/4/(N m)^2 -
      k*square k/(N m)^3 := by
  have a : (k:ℝ)*fall k 2=fall k 3+2*fall k 2 := by simpa using fall_mul k 2
  have b : (k:ℝ)*k=fall k 2+k := by simpa [fall1] using fall_mul k 1
  have u : square k-k*linear k= -fall k 2/2+(fall k 3+fall k 4/2)/4 := by
    rw [square,linear,fall1]
    linarith
  have t : linear k-(k:ℝ)= -fall k 2/2 := by rw [linear,fall1];ring
  have z := positive m
  unfold model
  field_simp
  linarith [congrArg (fun a : ℝ => a*N m^2) t,congrArg (fun a : ℝ => a*N m) u]

theorem upper (k : ℕ) (a : j≤4) : 0≤fall k j ∧ fall k j≤((k:ℝ)+1)^4 := by
  refine ⟨by unfold fall;positivity,(fall_le k j).trans ?_⟩
  exact (pow_le_pow_left₀ (by positivity) (by linarith : (k:ℝ)≤k+1) j).trans
    (pow_le_pow_right₀ (by simp) a)

theorem linear_le (k : ℕ) : |linear k|≤((k:ℝ)+1)^4 := by
  rw [abs_le,linear];constructor <;> linarith [upper k (by decide : 1≤4),upper k (by decide : 2≤4)]

theorem square_le (k : ℕ) : |square k|≤2*((k:ℝ)+1)^4 := by
  rw [abs_le,square];constructor <;>
    linarith [abs_le.mp (linear_le k),upper k (by decide : 3≤4),upper k le_rfl]

theorem model_le (m k : ℕ) : |model m k| ≤ 4*((k:ℝ)+1)^4 := by
  have t : 1≤N m := by unfold N;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have d : 1≤(N m)^2 := one_le_pow₀ t
  have a : 1≤((k:ℝ)+1)^4 := one_le_pow₀ (by simp)
  have b := (div_le_self (abs_nonneg (linear k)) t).trans (linear_le k)
  have c := (div_le_self (abs_nonneg (square k)) d).trans (square_le k)
  unfold model
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_one,abs_div,abs_div,abs_of_pos (positive _),abs_of_pos (by linarith : 0<N m^2)]
  linarith

end
end PetalProbability.Dinner
