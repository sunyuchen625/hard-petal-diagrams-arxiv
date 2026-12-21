import DinnerResidual

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

def w (k : ℕ) := Chance.weight 2 k
def z (k : ℕ) := Chance.weight (-2) k
def power (d k : ℕ) := w k*((k:ℝ)+1)^d

theorem shifted (k j : ℕ) :
    z (k+j)*fall (k+j) j = z k*(-2)^j := by
  have e : (k.factorial:ℝ) * ((k+j).descFactorial j:ℝ) = ((k+j).factorial:ℝ) := by
    have h := Nat.factorial_mul_descFactorial (show j≤k+j by omega)
    rw [Nat.add_sub_cancel] at h;exact_mod_cast h
  unfold z Chance.weight fall
  have a : 0<((k+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have b : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [pow_add]
  field_simp
  rw [←e]
  ring

theorem falling_sum (j : ℕ) :
    HasSum (fun k => z k*fall k j) (Real.exp (-2)*(-2)^j) := by
  apply (hasSum_nat_add_iff' j).mp
  have h : (∑ i∈range j, z i*fall i j)=0 := by
    exact sum_eq_zero fun i t => by simp [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp t)]
  rw [h,sub_zero]
  exact ((distribution (-2)).mul_right ((-2)^j)).congr_fun (fun k => shifted k j)

theorem linear_sum :
    HasSum (fun k => z k*linear k) (Real.exp (-2)*(-4)) := by
  have t := (falling_sum 1).sub ((falling_sum 2).div_const 2)
  rw [show Real.exp (-2)*(-4)=Real.exp (-2)*(-2)^1-Real.exp (-2)*(-2)^2/2 by ring]
  exact t.congr_fun fun i => by unfold linear;ring

theorem square_sum : HasSum (fun k => z k*square k) 0 := by
  have t := (linear_sum.sub ((falling_sum 3).div_const 4)).add ((falling_sum 4).div_const 8)
  rw [show Real.exp (-2)*(-4)-Real.exp (-2)*(-2)^3/4+Real.exp (-2)*(-2)^4/8=0 by ring] at t
  exact t.congr_fun fun i => by unfold square;ring

theorem model_sum (m : ℕ) : HasSum (fun k => z k*model m k) (Real.exp (-2)*(1-4/N m)) := by
  have t := ((distribution (-2)).add (linear_sum.div_const (N m))).add
    (square_sum.div_const ((N m)^2))
  rw [show Real.exp (-2)*(1-4/N m)=
    Real.exp (-2)+Real.exp (-2)*(-4)/N m+0/(N m)^2 by ring]
  exact t.congr_fun fun i => by unfold z model;ring

theorem pos (k : ℕ) : 0<w k := by unfold w Chance.weight;positivity

theorem next (k : ℕ) : (k+1:ℝ)*w (k+1)=2*w k := by
  rw [w,w,Chance.weight,Chance.weight,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem power_sum (d : ℕ) : Summable (power d) := by
  induction d with
  | zero => unfold power w;simpa only [pow_zero,mul_one] using (distribution 2).summable
  | succ d ih =>
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le _ _ (ih.mul_left (2^(d+1)*2))
    · intro k
      unfold power
      have := pos (k+1)
      positivity
    intro k
    have h : (k:ℝ)+1+1≤2*((k:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    simp only [power,Nat.cast_add,Nat.cast_one]
    have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h (d+1)) (pos (k+1)).le
    apply t.trans_eq
    rw [mul_pow,pow_succ ((k:ℝ)+1)]
    linear_combination 2^(d+1) * ((k:ℝ)+1)^d * next k

end
end PetalProbability.Dinner
