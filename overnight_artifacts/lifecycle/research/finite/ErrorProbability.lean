import ErrorSum
import CyclicLoss

/-! Pass from the signed sum to probability on the cyclic quotient. -/
namespace PetalProbability.Switch
open Finset Stein PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem expectation (hm : 2≤m) :
    (∑ p : Cycle m, error p) =
      ((univ.filter (gapFree (m:=m))).card:ℝ) -
        Fintype.card (Cycle m)*Real.exp (-rate m) := by
  have hz : 0<rate m := lt_of_lt_of_le (by norm_num) (rate_bounds _ hm).1
  have eq : (∑ p : Cycle m, if count p=0 then (1:ℝ) else 0) =
      ((univ.filter (gapFree (m:=m))).card:ℝ) := by
    calc
      _ = ∑ _ ∈ univ.filter (gapFree (m:=m)), (1:ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro p _
        simp [count_zero]
      _ = _ := by simp
  simp only [error,mul_sub,sum_sub_distrib,← mul_sum]
  rw [← size_bias, mul_sum, ← sum_sub_distrib]
  simp_rw [equation hz]
  rw [sum_sub_distrib,eq,sum_const,card_univ,nsmul_eq_mul]

theorem first_bound (hm : 2≤m) :
    |((univ.filter (gapFree (m:=m))).card:ℝ) / Fintype.card (Cycle m) - Real.exp (-rate m)| ≤
      3*ceiling/(2*(m:ℝ)+5) := by
  have t : (0:ℝ)<Fintype.card (Cycle m) := by
    exact_mod_cast (Fintype.card_pos (α:=Cycle m))
  have e:=total hm
  rw [expectation hm] at e
  have b:=div_le_div_of_nonneg_right e t.le
  have r : |((univ.filter (gapFree (m:=m))).card:ℝ) / Fintype.card (Cycle m) - Real.exp (-rate m)| =
      |((univ.filter (gapFree (m:=m))).card:ℝ) -
        Fintype.card (Cycle m)*Real.exp (-rate m)| / Fintype.card (Cycle m) := by
    rw [show ((univ.filter (gapFree (m:=m))).card:ℝ) / Fintype.card (Cycle m) - Real.exp (-rate m) =
      (((univ.filter (gapFree (m:=m))).card:ℝ) -
        Fintype.card (Cycle m)*Real.exp (-rate m)) / Fintype.card (Cycle m) by field_simp,
        abs_div,abs_of_pos t]
  rw [r]
  exact b.trans_eq (by field_simp)

theorem shift (hm : 2≤m) :
    |Real.exp (-rate m)-Real.exp (-2)| ≤ (9/28)/(2*(m:ℝ)+5) := by
  let δ : ℝ:=2/(2*(m:ℝ)+4)
  have eq : rate m=2+δ := by unfold rate δ; field_simp; ring
  have lo:= (rate_bounds m hm).1
  have sign : Real.exp (-rate m)≤Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have mul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ)) (Real.exp_pos (-2)).le
  rw [← Real.exp_add,show -2+ -δ = -rate m by linarith] at mul
  have t:=mul_le_mul_of_nonneg_right exp_neg_two.le (show 0≤δ by unfold δ; positivity)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr sign)]
  refine le_trans (b:=1/7*δ) (by linarith) ?_
  have x : 2≤(m:ℝ) := by exact_mod_cast hm
  unfold δ
  field_simp
  linarith

theorem cyclic_avoid (hm : 2≤m) :
    let N : ℝ := 2*m+5
    |((univ.filter fun q : CyclicCycle m => gapFree q.val).card:ℝ) /
        Fintype.card (CyclicCycle m) - Real.exp (-2)| ≤ (61/28)/N := by
  intro N
  rw [cyclic_prob_eq gapFree Match.shift_A]
  refine (abs_sub_le _ (Real.exp (-rate m)) _).trans
    ((add_le_add (first_bound hm) (shift hm)).trans ?_)
  unfold ceiling N
  rw [← add_div]
  norm_num

theorem cyclic_avoid_stated (hm : 2≤m) :
    let N : ℝ := 2*m+5
    |((univ.filter fun q : CyclicCycle m => gapFree q.val).card:ℝ) /
        Fintype.card (CyclicCycle m) - Real.exp (-2)| ≤ 9/(4*N) := by
  intro N
  refine (cyclic_avoid hm).trans ?_
  unfold N
  field_simp
  norm_num

end
end PetalProbability.Switch
#print axioms PetalProbability.Switch.cyclic_avoid
#print axioms PetalProbability.Switch.cyclic_avoid_stated
