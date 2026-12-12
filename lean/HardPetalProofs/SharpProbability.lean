import ProbabilityBound

namespace PetalProbability
open Finset

private theorem fromThree {m t : ℕ} (h : 3 ≤ t) (hl : t ≤ m/2) : f m t ≤ f m 3 := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ j h ih => exact (decreasing hl).trans (ih (by omega))

theorem sharpTail {m : ℕ} (hm : 2 ≤ m) :
    (∑ j ∈ range (m/2-1), f m (j+2)) ≤ 8/((2*(m:ℝ)-1)*(2*m+2)) := by
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have d₁ : 0 < 2*(m:ℝ)-1 := by linarith
  by_cases hs : m < 4
  · rw [show m/2-1=0 by omega, range_zero, sum_empty]
    positivity
  let q := m/2-2
  have eq : m/2-1=q+1 := by dsimp [q]; omega
  have H : (∑ j ∈ range (m/2-1), f m (j+2)) ≤ (q:ℝ)*f m 3 + f m 2 := by
    rw [eq, sum_range_succ']
    apply add_le_add_left
    calc
      _ ≤ ∑ _j ∈ range q, f m 3 := by
        apply sum_le_sum
        intro j hj
        have := mem_range.mp hj
        apply fromThree <;> omega
      _ = _ := by simp
  have h₃ : f m 3=f m 2*5/(2*(m:ℝ)-5) := by
    convert ratio (m:=m) (t:=2) (by omega) using 1
    norm_num
    ring_nf
  apply H.trans
  have four : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have qle : 2*(q:ℝ)+4 ≤ m := by exact_mod_cast (show 2*q+4 ≤ m by dsimp [q]; omega)
  have d₃ : 0 < 2*(m:ℝ)-3 := by linarith
  have d₅ : 0 < 2*(m:ℝ)-5 := by linarith
  have prod : 0 ≤ ((m:ℝ)-6)*(m-7) := by
    rcases le_or_gt m 6 with h|h
    · have : (m:ℝ) ≤ 6 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (7:ℝ) ≤ m := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  rw [h₃, fTwo hm]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right qle (show 0 ≤ (m:ℝ)+1 by positivity)]

theorem sharpFactor {m : ℕ} (hm : 2 ≤ m) {N : ℝ} (h : N=2*(m:ℝ)+5) :
    N/((N-2)*(N-4)) *
      (1 + (N-3)*(∑ j ∈ range (m/2-1), f m (j+2))) ≤
        N*(N+2)/((N-2)*(N-4)*(N-6)) := by
  have hN : 9 ≤ N := by linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
  have d₂ : 0 < N-2 := by linarith
  have d₃ : 0 < N-3 := by linarith
  have d₄ : 0 < N-4 := by linarith
  have d₆ : 0 < N-6 := by linarith
  have tail := sharpTail hm
  rw [show 2*(m:ℝ)-1=N-6 by linarith, show 2*(m:ℝ)+2=N-3 by linarith] at tail
  refine (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left tail d₃.le) _) (by positivity)).trans_eq ?_
  field_simp
  ring

end PetalProbability

#print axioms PetalProbability.fromThree
#print axioms PetalProbability.sharpTail
#print axioms PetalProbability.sharpFactor
