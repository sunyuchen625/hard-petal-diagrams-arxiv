import LengthsFinite

namespace PetalProbability.Lengths
open Finset Chance Local Marks Series
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem from4 (h : 4≤t) (b : t≤m/2) : f m t ≤ f m 4 := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (decreasing b).trans (ih (by omega))

theorem tail_sum (h : 20≤m) :
    ∑ j∈range (m/2-2), f m (j+3) ≤ 1800/(N m)^3 := by
  have w : (20:ℝ)≤m := by exact_mod_cast h
  have y := pos m
  have z : 0<2*(m:ℝ)-1 := by linarith
  have z₁ : 0<2*(m:ℝ)-3 := by linarith
  have z₂ : 0<2*(m:ℝ)-2*(2:ℕ)-1 := by push_cast;linarith
  have z₃ : 0<2*(m:ℝ)-2*(3:ℕ)-1 := by push_cast;linarith
  have g₂ : f m 2 ≤ 12/(N m)^2 := by
    rw [fTwo (by omega)]
    field_simp
    unfold N;nlinarith
  have g₃ : f m 3 ≤ 120/(N m)^3 := by
    rw [ratio (show 2<m by omega)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g₂
      (by positivity)) z₂.le).trans ?_
    field_simp
    unfold N
    push_cast
    rw [div_le_iff₀ (by linarith)]
    linarith
  have g₄ : f m 4 ≤ 1680/(N m)^4 := by
    rw [ratio (show 3<m by omega)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g₃
      (by positivity)) z₃.le).trans ?_
    field_simp
    unfold N
    push_cast
    rw [div_le_iff₀ (by linarith)]
    linarith
  let q := m/2-3
  have k : (q:ℝ) ≤ N m := by
    have : (q:ℝ)≤m := by exact_mod_cast (show q≤m by unfold q;omega)
    unfold N;linarith
  rw [show m/2-2=q+1 by unfold q;omega,sum_range_succ']
  have a (i : ℕ) (d : i∈range q) : f m (i+1+3) ≤ 1680/(N m)^4 := by
    have := mem_range.mp d
    exact (from4 (by omega) (by unfold q at *;omega)).trans g₄
  have b := sum_bound a
  rw [card_range] at b
  exact (add_le_add (b.trans (mul_le_mul_of_nonneg_right k (by positivity))) g₃).trans_eq
    (by field_simp;ring)

end
end PetalProbability.Lengths
