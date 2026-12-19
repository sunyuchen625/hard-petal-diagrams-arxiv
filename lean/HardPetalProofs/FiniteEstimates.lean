import PetalumaBridge

/-! Intermediate estimates from Section S4 and the last arithmetic step
of Theorem 5.1. The switch and the conditional matching distribution
are arguments in the text, not hypotheses silently discharged here. -/
namespace PetalProbability
open Finset
noncomputable section

private theorem trunc_lt (k : ℕ) :
    ∑ i ∈ range k, (2 : ℝ)^i / i.factorial < Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) (k+1)
  rw [sum_range_succ] at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h

theorem exp_two_bounds : 7 < Real.exp 2 ∧ Real.exp 2 < 8 := by
  have h := trunc_lt 5
  norm_num [sum_range_succ, Nat.factorial] at h
  refine ⟨h, ?_⟩
  have u := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 3) (by decide)
  norm_num [sum_range_succ, Nat.factorial] at u
  rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 1]

private theorem first_moment (k : ℕ) :
    ∑ i ∈ range k, (i:ℝ)*2^i/i.factorial < 2*Real.exp 2 := by
  cases k with
  | zero => simp [Real.exp_pos]
  | succ k =>
    rw [sum_range_succ']
    have e : ∑ i ∈ range k, ((i+1:ℕ):ℝ)*2^(i+1)/(i+1).factorial =
        2 * ∑ i ∈ range k, (2:ℝ)^i/i.factorial := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [e]
    push_cast
    linarith [trunc_lt k]

theorem second_moment_strict (K : ℕ) :
    ∑ i ∈ range (K+1), (i:ℝ)^2*2^i/i.factorial < 6*Real.exp 2 ∧
    6*Real.exp 2 < 48 := by
  refine ⟨?_, by linarith [exp_two_bounds.2]⟩
  rw [sum_range_succ']
  have e : ∑ i ∈ range K, ((i+1:ℕ):ℝ)^2*2^(i+1)/(i+1).factorial =
      2*(∑ i ∈ range K, (i:ℝ)*2^i/i.factorial) +
      2*(∑ i ∈ range K, (2:ℝ)^i/i.factorial) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
  rw [e]
  push_cast
  linarith [first_moment K, trunc_lt K]

theorem cubic_identity {N : ℝ} (h : 9 ≤ N) :
    9*(N-2)*(N-4)*(N-6)-N^2*(N+2) =
      8*(N-9)^3 + 106*(N-9)^2 + 360*(N-9) + 54 ∧
    N*(N+2)/((N-2)*(N-4)*(N-6)) < 9/N := by
  have d : 0 ≤ N-9 := by linarith
  have e : 9*(N-2)*(N-4)*(N-6)-N^2*(N+2) =
      8*(N-9)^3 + 106*(N-9)^2 + 360*(N-9) + 54 := by ring
  refine ⟨e, ?_⟩
  rw [div_lt_div_iff₀
    (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)]
  have p : 0 < 8*(N-9)^3 + 106*(N-9)^2 + 360*(N-9) + 54 := by positivity
  linarith

theorem error_budget {N : ℝ} (h : 0 < N) :
    3/(2*N) + 3/(2*N)*48 + 1/N = 149/(2*N) ∧ 149/(2*N) < 75/N := by
  constructor <;> field_simp <;> norm_num

/-- The fourth Bonferroni polynomial after cancelling the path-edge
counts. The same expression includes the zero terms at r = 4 and 6. -/
theorem matching_fraction {r : ℝ} (hr : 4 ≤ r) :
    1 - 1 + (r-2)/(2*(r-1)) - (r-4)/(6*(r-1)) +
       (r-4)*(r-6)/(24*(r-1)*(r-3)) =
      1/3 + (r-4)*(r-6)/(24*(r-1)*(r-3)) ∧
    1/3 + (r-4)*(r-6)/(24*(r-1)*(r-3)) < 3/8 := by
  have h₁ : 0 < r-1 := by linarith
  have h₃ : 0 < r-3 := by linarith
  constructor <;> field_simp <;> linarith

/-- Combine the two terms in the switch estimate, without rounding
the 61/28 to 9/4 first. -/
theorem switch_budget {N : ℝ} (h : 9 ≤ N) :
    3*((4*N+3)/(7*N)) + 2*N/(7*(N-1)) ≤ 61/28 ∧
    (61:ℝ)/28 < 9/4 := by
  have n : 0 < N := by linarith
  have h' : 0 < N-1 := by linarith
  refine ⟨?_, by norm_num⟩
  have u : (4*N+3)/(7*N) ≤ 13/21 := by field_simp; linarith
  have v : 2*N/(7*(N-1)) ≤ 9/28 := by field_simp; linarith
  linarith

theorem large_loss {N : ℝ} (h : 23 ≤ N) :
    3/8*(N*(N+2)/((N-2)*(N-4)*(N-6))) < 3/(4*N) := by
  have n : 0 < N := by linarith
  have h₂ : 0 < N-2 := by linarith
  have h₄ : 0 < N-4 := by linarith
  have h₆ : 0 < N-6 := by linarith
  have hx : 0 ≤ N-23 := by linarith
  have e : 0 < (N-23)^3 + 43*(N-23)^2 + 479*(N-23) + 341 := by positivity
  field_simp
  linarith

/-- Last inference of Theorem 5.1 from the two sharper probability
bounds. This does not assume that a cyclic word is a minimal diagram. -/
theorem combine_bounds {m : ℕ} (hm : 2 ≤ m) (A R : ℝ) (hr : 0 ≤ R)
    (hra : R ≤ A)
    (ha : |A - Real.exp (-2)| ≤ 9/(4*(2*(m:ℝ)+5)))
    (hl : let N := 2*(m:ℝ)+5
          A-R ≤ 3/8*(N*(N+2)/((N-2)*(N-4)*(N-6)))) :
    |R - Real.exp (-2)| ≤ 3/(2*(m:ℝ)+5) := by
  let N := 2*(m:ℝ)+5
  change |A - Real.exp (-2)| ≤ 9/(4*N) at ha
  change |R - Real.exp (-2)| ≤ 3/N
  change A-R ≤ 3/8*(N*(N+2)/((N-2)*(N-4)*(N-6))) at hl
  have n : 0 < N := by dsimp [N]; positivity
  rw [abs_le] at ha ⊢
  have e : 9/(4*N) + 3/(4*N) = 3/N := by field_simp; norm_num
  have d : 0 < 3/(4*N) := by positivity
  refine ⟨?_, by linarith⟩
  by_cases h : 9 ≤ m
  · have hN : 23 ≤ N := by
      dsimp [N]
      have : 9 ≤ (m:ℝ) := by exact_mod_cast h
      linarith
    linarith [large_loss hN]
  · have hN : N ≤ 21 := by
      dsimp [N]
      have : (m:ℝ) ≤ 8 := by exact_mod_cast (show m ≤ 8 by omega)
      linarith
    have e' : Real.exp (-2) < 1/7 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) exp_two_bounds.1
    have f : 1/7 ≤ 3/N := by field_simp; linarith
    linarith

end
end PetalProbability
#print axioms PetalProbability.second_moment_strict
#print axioms PetalProbability.exp_two_bounds
#print axioms PetalProbability.cubic_identity
#print axioms PetalProbability.error_budget
#print axioms PetalProbability.matching_fraction
#print axioms PetalProbability.switch_budget
#print axioms PetalProbability.large_loss
#print axioms PetalProbability.combine_bounds
