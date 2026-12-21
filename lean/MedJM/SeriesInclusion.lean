import SeriesTriple

namespace PetalProbability.Series
open Finset Chance Local Marks
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

def marked (m : ℕ) := Pr (m:=m) (fun p => clear p ∧ anyMark p)

theorem inclusion (h : 20≤m) :
    |marked m-incidence m+overlap m/2| ≤ 12288/(N m)^3 := by
  have u (p : P m) :
      |bit (clear p ∧ anyMark p)-bit (clear p)*L p+(1/2)*(bit (clear p)*L₂ p)|≤3*L₃ p := by
    by_cases e : clear p
    · rw [yes e,and_iff_right e,one_mul,one_mul,one_div,inv_mul_eq_div]
      exact small_card (active p)
    simp only [e,false_and,no not_false,zero_mul,mul_zero,sub_self,add_zero,abs_zero]
    exact mul_nonneg (by norm_num) (falling_nn _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (bound_three h)
    (by norm_num : (0:ℝ)≤3)).trans_eq (show 3*(4096/(N m)^3)=12288/(N m)^3 by ring))
  rw [←first_eq,←second_eq,div_eq_inv_mul,show (2:ℝ)⁻¹=1/2 by norm_num]
  unfold marked Pr mean
  rw [←mul,←Chance.sub,←Chance.add,←mul]
  exact (abs_avg ..).trans (mono (fun p _ => u p))

def comp (m : ℕ) :=
  N m*(Events.avoid m/((N m-2)*(N m-4)))-c/(N m)^2/2
theorem correction (h : 20≤m) :
    |marked m-comp m|≤737000000/(N m)^3 := by
  have a := total_double h
  have b := total_single h
  have z := inclusion h
  rw [abs_le] at a b z ⊢
  unfold comp
  simp only [div_eq_mul_inv] at a b z ⊢
  have := pos m
  constructor <;> linarith [show 0<((N m)^3)⁻¹ by positivity]

def lossTerm (m : ℕ) := c*(1/N m+3/(2*(N m)^2))
theorem linear (h : 20≤m) :
    |comp m-(c/(N m-2)-c/(N m)^2/2)| ≤ Dinner.errorConstant/(N m)^3 := by
  have z := big (show 10≤m by omega)
  have t := pos m
  have w := Marks.positive h 2 (by norm_num)
  have y := Marks.positive h 4 (by norm_num)
  have r : 0≤N m/((N m-2)*(N m-4)) := by positivity
  have v : N m/((N m-2)*(N m-4))≤1 := by field_simp;nlinarith
  have b := Dinner.avoid_error (show 10≤m by omega)
  change |Events.avoid m-c*(1-4/N m)| ≤ _ at b
  rw [comp,sub_sub_sub_cancel_right,
    show N m*(Events.avoid m/((N m-2)*(N m-4)))-c/(N m-2)=
      N m/((N m-2)*(N m-4))*(Events.avoid m-c*(1-4/N m)) by field_simp,
    abs_mul,abs_of_nonneg r]
  exact (mul_le_of_le_one_left (abs_nonneg _) v).trans b

theorem short_order (h : 20≤m) :
    |marked m-lossTerm m|≤(737000008+Dinner.errorConstant)/(N m)^3 := by
  have z := big (show 10≤m by omega)
  have t := pos m
  have w := Marks.positive h 2 (by norm_num)
  have u : |1/(N m-2)-1/(N m)^2/2-(1/N m+3/(2*(N m)^2))| ≤ 8/(N m)^3 := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  have e : |c/(N m-2)-c/(N m)^2/2-lossTerm m| ≤ 8/(N m)^3 := by
    have v := (multiply c_range.1.le u).trans
      (mul_le_of_le_one_left (by positivity) c_range.2)
    unfold lossTerm
    convert v using 2
    ring
  exact (tri (correction h) (tri (linear h) e)).trans_eq (by ring)

end
end PetalProbability.Series
