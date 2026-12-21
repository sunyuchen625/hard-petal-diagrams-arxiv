import SeriesDistant

namespace PetalProbability.Series
open Finset Chance Local Marks
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

def cross (x y : H m) := if x=y then 0 else jointClear fun p => mark x p ∧ mark y p
def incidence (m : ℕ) := ∑ x : H m, jointClear (mark x)
def overlap (m : ℕ) := ∑ x : H m, ∑ y, cross x y

theorem total_single (h : 20≤m) :
    |incidence m-N m*(Events.avoid m/((N m-2)*(N m-4)))|≤736000000/(N m)^3 := by
  have := pos m
  exact (bound_sum_all (F:=fun x => jointClear (mark x)) (marked_clear h)).trans_eq
    (by field_simp)

theorem nearby (h : 20≤m) (x y : H m) :
    |cross x y-c/(N m)^4|≤257/(N m)^4 := by
  have t := pos m
  have a : 0≤cross x y ∧ cross x y ≤ scale m 4 := by
    unfold cross
    split
    · exact ⟨le_rfl,(scale_pos ..).le⟩
    next g => exact ⟨prob_nn _,(le (fun _ j => j.1)).trans (Marks.together h g)⟩
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg a.1,abs_of_nonneg (div_nonneg c_range.1.le (by positivity))]
  refine (add_le_add a.2 (div_le_div_of_nonneg_right c_range.2 (by positivity))).trans_eq ?_
  unfold scale;ring

theorem line (h : 20≤m) (x : H m) :
    |(∑ y, cross x y)-c/(N m)^3|≤1120000/(N m)^4 := by
  have t := pos m
  let F := fun y => |cross x y-c/(N m)^4|
  have b : ((close x).card:ℝ)≤49 := by exact_mod_cast close_count x
  have d : (((close x)ᶜ.card:ℕ):ℝ)≤N m := (Nat.cast_le.mpr (card_le_univ _)).trans_eq (size m)
  have a : ∑ y∈close x, F y≤49*(257/(N m)^4) :=
    (sum_bound (fun i _ => nearby h x i)).trans (mul_le_mul_of_nonneg_right b (by positivity))
  have g : ∑ y∈(close x)ᶜ, F y≤N m*(1100000/(N m)^5) := by
    refine (sum_bound (fun y (u : y∈(close x)ᶜ) => ?_)).trans
      (mul_le_mul_of_nonneg_right d (by positivity))
    have r : far x y := by by_contra z;exact mem_compl.mp u (near_iff.mpr z)
    unfold F cross
    rw [ite_eq_right (far_ne r)]
    exact distant_clear h r
  have e : ∑ _ : H m, c/(N m)^4=c/(N m)^3 := by
    rw [sum_const,nsmul_eq_mul,card_univ,size];field_simp
  rw [←e,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  change ∑ y, F y≤_
  rw [←sum_add_sum_compl (close x)]
  exact (add_le_add a g).trans (by field_simp;norm_num)

theorem total_double (h : 20≤m) :
    |overlap m-c/(N m)^2|≤1120000/(N m)^3 := by
  have := pos m
  have k := bound_sum_all (F:=fun x => ∑ y, cross x y) (line h)
  rwa [show N m*(c/(N m)^3)=c/(N m)^2 by field_simp,
    show N m*(1120000/(N m)^4)=1120000/(N m)^3 by field_simp] at k

end
end PetalProbability.Series
