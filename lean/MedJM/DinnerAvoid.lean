import DinnerSeries

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

open PetalumaBridge

def alt (m k : ℕ) : ℝ := (-1)^k*moment m k

theorem bound_X (p : P m) : X p≤n m := by
  unfold X W cnt
  exact (card_filter_le ..).trans (by rw [card_univ,Fintype.card_fin])

theorem vanish {k : ℕ} (h : n m<k) : moment m k=0 := by
  unfold moment mean
  rw [show (0:ℝ)=avg (univ : Panel m) (fun _ => 0) from (const univ_nonempty 0).symm]
  exact same (fun p _ => by rw [Nat.choose_eq_zero_of_lt ((bound_X p).trans_lt h),Nat.cast_zero])

theorem alt_sum (x n : ℕ) (h : x≤n) :
    (∑ k∈range (n+1), (-1:ℝ)^k*(x.choose k:ℝ))=bit (x=0) := by
  rw [←sum_subset (range_mono (Nat.add_le_add_right h 1)) (by
    intro k _ a
    have u := mt mem_range.mpr a
    simp [Nat.choose_eq_zero_of_lt (show x<k by omega)])]
  have t := add_pow (-1:ℝ) 1 x
  simp only [one_pow,mul_one] at t
  rw [←t,neg_add_cancel]
  by_cases b : x=0
  · simp [b]
  rw [zero_pow b,no b]

theorem avoid_eq (m : ℕ) : Events.avoid m=Pr (m:=m) (fun p => X p=0) := by
  have k := cyclic (m:=m) gapFree (by
    intro p z
    rw [←Switch.count_zero,←Switch.count_zero,Switch.rotate])
  simp only [gap_free] at k
  exact k

theorem exact_sum (m : ℕ) : HasSum (alt m) (Events.avoid m) := by
  have t : HasSum (alt m) (∑ k∈range (n m+1), alt m k) :=
    hasSum_sum_of_ne_finset_zero (fun k a => by
      have := mt mem_range.mpr a
      simp [alt,vanish (show n m<k by omega)])
  convert t using 1
  rw [avoid_eq]
  simp only [alt,moment,Pr,mean,←Chance.mul,←sums,alt_sum _ _ (bound_X _)]

theorem final_count (m : ℕ) : moment m (n m) ≤ moment m (M m) := by
  apply mono
  intro p _
  have t : X p≤n m := bound_X p
  rw [Nat.cast_le]
  rcases t.eq_or_lt with e|e
  · rw [e,Nat.choose_self]
    exact Nat.choose_pos (by unfold n M;omega)
  rw [Nat.choose_eq_zero_of_lt e]
  exact Nat.zero_le _

theorem last (m : ℕ) : moment m (n m) ≤ w (n m)*(N m)^2 := by
  have v : corr m (M m) ≤ 1 :=
    le_const zero_le_one fun _ _ => (half _).1
  apply (final_count m).trans
  rw [mass_formula (show M m<n m by unfold M n;omega),mass,msize,sub_sub_cancel,div_one]
  have e := next (M m)
  rw [msize,sub_add_cancel,show M m+1=n m from rfl] at e
  change w (M m)*_ ≤ _
  have z := pos (M m)
  have a := positive m
  nlinarith [mul_le_of_le_one_right (mul_pos z a).le v,congrArg (fun x => x*N m) e]

end
end PetalProbability.Dinner
