import PairProbability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace PetalProbability
open Finset
theorem fOne {m : ℕ} (hm : 2≤m) : f m 1=1/(2*(m:ℝ)-1) := by
  have H:=ratio (m:=m) (t:=0) (by omega)
  simpa [f] using H
theorem fTwo {m : ℕ} (hm : 2≤m) : f m 2=3/((2*(m:ℝ)-1)*(2*m-3)) := by
  have H:=ratio (m:=m) (t:=1) (by omega)
  rw [fOne hm] at H
  norm_num at H
  rw [H]
  have p : (2:ℝ)≤m := by exact_mod_cast hm
  rw [show 2*(m:ℝ)-2-1=2*m-3 by ring]
  generalize ha : 2*(m:ℝ)-1=A at *
  generalize hb : 2*(m:ℝ)-3=B at *
  field_simp [show A≠0 by linarith,show B≠0 by linarith]
theorem decreasing {m t : ℕ} (h : t+1≤m/2) : f m (t+1)≤f m t := by
  rw [ratio (by omega)]
  have ht : 2*(t:ℝ)+2≤m := by exact_mod_cast (show 2*t+2≤m by omega)
  apply (div_le_iff₀ (by linarith)).mpr
  have nonneg : 0≤f m t := by unfold f; positivity
  push_cast; exact mul_le_mul_of_nonneg_left (by linarith) nonneg
private theorem tail (m : ℕ) {t : ℕ} (h : 2≤t) (hl : t≤m/2) : f m t≤f m 2 := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ j h ih => exact (decreasing hl).trans (ih (by omega))
theorem sumBound {m : ℕ} (hm : 2≤m) :
    (∑ j ∈ range (m/2), f m (j+1)) ≤ 2/(2*(m:ℝ)-1) := by
  let q := m/2-1
  have eq : m/2=q+1 := by dsimp [q]; omega
  have mq : 3*q < 2*m-3 := by dsimp [q]; omega
  have H := calc
    (∑ j ∈ range (m/2), f m (j+1)) = (∑ j ∈ range q, f m ((j+1)+1)) + f m 1 := by
      rw [eq,Finset.sum_range_succ']
    _ ≤ (∑ _j ∈ range q, f m 2)+f m 1 := by
      apply add_le_add_left; apply Finset.sum_le_sum
      intro j hj; have := mem_range.mp hj
      apply tail <;> omega
    _ = (q:ℝ)*(3/((2*(m:ℝ)-1)*(2*m-3)))+1/(2*m-1) := by simp [fOne hm,fTwo hm]
  apply H.trans
  have pp : (2:ℝ)≤m := by exact_mod_cast hm
  have uq : (3:ℝ)*q < 2*(m:ℝ)-3 := by exact_mod_cast (show (3*q:ℝ)<2*(m:ℝ)-3 by
    have h₁ : 3*q+3 < 2*m := by omega
    exact (lt_sub_iff_add_lt).mpr (by exact_mod_cast h₁))
  have D : 0<2*(m:ℝ)-1 := by linarith
  have E : 0<2*(m:ℝ)-3 := by linarith
  field_simp [D,E]; linarith
theorem finalFactor {N : ℝ} (h : 9≤N) :
    N/(N-2)*(1/(N-4)+(N-3)/(N-4)*(2/(N-6)))=3*N/((N-2)*(N-6)) := by
  field_simp [show N-2≠0 by linarith,show N-4≠0 by linarith,show N-6≠0 by linarith]; ring
end PetalProbability
