import OrbitExceptional

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def toll (m : ℕ) := 2*Pr (m:=m) exception+mean (m:=m) L₃
theorem toll_bound (h : 20≤m) :
    toll m ≤ (2*K+4096)/(N m)^3 :=
  (add_le_add (mul_le_mul_of_nonneg_left (exceptional h) (by norm_num : (0:ℝ)≤2))
    (bound_three h)).trans_eq (by ring)

theorem first_weight (m : ℕ) :
    (∑ x : H m, Pr (fun p => mark x p ∧ exception p))≤toll m := by
  unfold Pr mean toll Pr mean
  rw [←sums,←mul,←Chance.add]
  refine mono fun p _ => ?_
  simp only [←and_mul,←sum_mul]
  have u := as_sum (Series.active p)
  simp only [member] at u
  rw [←u]
  by_cases k : exception p
  · rw [yes k,mul_one,mul_one]
    rcases lt_or_ge (Series.active p).card 3 with l|l
    · exact le_add_of_le_of_nonneg (by exact_mod_cast (show (Series.active p).card≤2 by omega))
        (falling_nn _)
    exact le_add_of_nonneg_of_le (by norm_num) (falling_large l).1
  rw [no k,mul_zero,mul_zero,zero_add];exact falling_nn _

theorem second_weight (m : ℕ) :
    (∑ x : H m, ∑ y∈univ.erase x, Pr (fun p => mark x p ∧ mark y p ∧ exception p))≤toll m := by
  unfold Pr mean toll Pr mean
  simp only [←sums]
  rw [←mul,←Chance.add]
  refine mono fun p _ => ?_
  have v : (∑ x, ∑ y∈univ.erase x, bit (mark x p ∧ mark y p ∧ exception p))=
      Series.second (Series.active p)*bit (exception p) := by
    rw [Series.second,spread (Series.active p),sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have l : ((Series.active p).erase i).card =
      ((univ.erase i).filter (fun j => mark j p)).card := by
      congr 1;ext j;simp [Series.member]
    have t : ((((univ.erase i).filter (fun j => mark j p)).card):ℝ)=
        ∑ y∈univ.erase i, bit (mark y p) := by simp [bit]
    rw [l,t,member,mul_sum,sum_mul]
    simp only [←and_mul,mul_assoc]
  rw [v]
  by_cases k : exception p
  · rw [yes k,mul_one,mul_one]
    rcases lt_or_ge (Series.active p).card 3 with l|l
    · refine le_add_of_le_of_nonneg ?_ (falling_nn _)
      rw [card_second]
      have a : ((Series.active p).card:ℝ)≤2 := by exact_mod_cast (show (Series.active p).card≤2 by omega)
      nlinarith [Nat.cast_nonneg (α:=ℝ) (Series.active p).card]
    exact le_add_of_nonneg_of_le (by norm_num) (falling_large l).2.1
  rw [no k,mul_zero,mul_zero,zero_add];exact falling_nn _

end
end PetalProbability.Orbit
