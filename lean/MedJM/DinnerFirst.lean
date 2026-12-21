import DinnerVertices

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {k : ℕ}
theorem sum_one (m : ℕ) (F : ℕ → ℝ) :
    (∑ T∈arrays m 1, F (endsOf T).card) = N m * F 2 := by
  have u (T) (a : T∈arrays m 1) : F (endsOf T).card=F 2 := by
    have l := member.mp a
    have e := runs_lt (show T.card<n m by unfold n;omega) (by omega)
    exact congrArg F (by have := ends_size T;omega)
  rw [sum_congr rfl u,sum_const,nsmul_eq_mul,array_card,Nat.choose_one_right,size]

theorem first_exact (h : k≤n m) : momentRuns m k 1=N m*percent m k 2 :=
  (probability_runs h 1).trans (sum_one m _)

theorem near_count (m : ℕ) : raw m 2 1=N m := by
  rw [sum_extension,sum_one]
  simp [extensions]

theorem marked3 (m : ℕ) : raw m 3 1=N m*(N m-2) := by
  rw [sum_extension,sum_one]
  norm_num [extensions]
  exact .inl rfl

theorem pair_count (m : ℕ) : ((n m).choose 2:ℝ)=N m*(N m-1)/2 := by
  have t := Nat.choose_succ_right_eq (n m) 1
  rw [Nat.choose_one_right] at t
  have e := congrArg Nat.cast (α:=ℕ) (β:=ℝ) t
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by unfold n;omega),size] at e
  push_cast at e
  linarith

theorem sum_two (m : ℕ) (F : ℕ → ℝ) :
    (∑ T∈arrays m 2, F (endsOf T).card) =
      N m*F 3 + (N m*(N m-3)/2)*F 4 := by
  have u (T) (a : T∈arrays m 2) :
      F (endsOf T).card =
      ((runs T).card.choose 1:ℝ)*(F 3-F 4)+F 4 := by
    have l := member.mp a
    have e := runs_lt (show T.card<n m by unfold n;omega) (by omega)
    have v := ends_size T
    rcases (show (runs T).card=0 ∨ (runs T).card=1 by omega) with r|r
    · simp [r,show (endsOf T).card=4 by omega]
    rw [r,show (endsOf T).card=3 by omega]
    simp
  rw [sum_congr rfl u,sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,
    array_card,pair_count,←raw,near_count]
  ring

theorem second_exact (h : k≤n m) :
    momentRuns m k 2=N m*percent m k 3+(N m*(N m-3)/2)*percent m k 4 :=
  (probability_runs h 2).trans (sum_two m _)

theorem double3 (m : ℕ) : raw m 3 2=N m := by
  rw [sum_extension,sum_two]
  norm_num [extensions]

theorem triple_count (m : ℕ) : ((n m).choose 3:ℝ)≤N m^3 := by
  have t := Nat.choose_succ_right_eq (n m) 2
  have e := congrArg Nat.cast (α:=ℕ) (β:=ℝ) t
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by unfold n;omega),size,pair_count] at e
  push_cast at e
  have z : 5≤N m := by unfold N;linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [pow_succ,sq]
  nlinarith [mul_nonneg (show 0≤N m by linarith) (show 0≤N m^2 by positivity)]

end
end PetalProbability.Dinner
