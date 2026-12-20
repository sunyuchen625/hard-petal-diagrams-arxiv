import SteinSeries

/-! A uniform gradient bound from positive summands. -/
namespace PetalProbability.Stein
noncomputable section
variable {z : ℝ}

def summand (z : ℝ) (k j : ℕ) :=
  (k:ℝ)*z*(term z k j-term z (k+1) j)

theorem gradSum (hz : 0<z) {k : ℕ} (hk : 1≤k) :
    HasSum (summand z k) ((k:ℝ)*grad z k) := by
  rw [grad,sol_pos_index hk,sol_pos_index (show 1≤k+1 by omega),← mul_assoc]
  exact ((terms hz k).hasSum.sub (terms hz (k+1)).hasSum).mul_left _

private theorem part (z : ℝ) {k : ℕ} (hk : 1≤k) (j : ℕ) :
    summand z k j = Real.exp (-z)*z^(j+1)*(j+1:ℝ)*
      ((k.factorial:ℝ)/(k+j+1).factorial) := by
  cases k with
  | zero => omega
  | succ k =>
    have eq : k+1+1+j=k+1+j+1 := by omega
    rw [summand,term,term,eq,show k+1+1-1=k+1 by omega,Nat.add_sub_cancel,
        Nat.factorial_succ (k+1+j),Nat.factorial_succ k,pow_succ]
    push_cast
    have a : 0<((k+1+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
    ring

private theorem frac (k j : ℕ) (hk : 1≤k) :
    ((k.factorial:ℝ)/(k+j+1).factorial) ≤ ((1:ℕ).factorial:ℝ)/(1+j+1).factorial := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ h =>
    refine le_trans ?_ h
    rw [show k+1+j+1=k+j+1+1 by omega,Nat.factorial_succ k,Nat.factorial_succ (k+j+1)]
    push_cast
    have a : 0<((k+j+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k.factorial)]

theorem scaled (hz : 0<z) {k : ℕ} (hk : 1≤k) :
    0 ≤ (k:ℝ)*grad z k ∧ (k:ℝ)*grad z k ≤ grad z 1 := by
  have a:=gradSum hz hk
  have b:=gradSum hz (show 1≤1 by decide)
  simp only [Nat.cast_one,one_mul] at b
  constructor
  · refine a.nonneg ?_
    intro j
    rw [part z hk]
    positivity
  · rw [← a.tsum_eq,← b.tsum_eq]
    refine a.summable.tsum_le_tsum ?_ b.summable
    intro j
    rw [part z hk,part z le_rfl]
    exact mul_le_mul_of_nonneg_left (frac k j hk) (by positivity)

def ceiling : ℝ := 13/21

theorem ceiling_pos : 0<ceiling := by norm_num [ceiling]

theorem exp_neg_two : Real.exp (-2) < 1/7 := by
  rw [Real.exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) exp_two_bounds.1

theorem grad_one (lo : 2≤z) (hi : z≤9/4) : grad z 1≤ceiling := by
  have hz : 0<z := by linarith
  have e:=equation hz 1
  norm_num at e
  have k:=first z
  have f : Real.exp (-z) ≤ 1/7 := (Real.exp_le_exp.mpr (neg_le_neg lo)).trans exp_neg_two.le
  have h : 8/21 ≤ sol z 1 := by
    apply le_of_mul_le_mul_left _ hz
    linarith
  unfold grad ceiling
  norm_num
  linarith

theorem bounds (lo : 2≤z) (hi : z≤9/4) (k : ℕ) :
    0≤grad z k ∧ grad z k ≤ ceiling ∧ (k:ℝ)*grad z k ≤ ceiling := by
  cases k with
  | zero =>
    have e : grad z 0 = 0 := by simp [grad,sol]
    simpa [e] using ceiling_pos.le
  | succ k =>
    have t:=scaled (by linarith : 0<z) (show 1≤k+1 by omega)
    have a : 0 < ((k+1:ℕ):ℝ) := by positivity
    have b : 1 ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have c := nonneg_of_mul_nonneg_right t.1 a
    have d := t.2.trans (grad_one lo hi)
    exact ⟨c,le_trans (le_mul_of_one_le_left c b) d,d⟩

theorem telescope (lo : 2≤z) (hi : z≤9/4) (k l t : ℕ) (h : k≤l+t) :
    z*(sol z l-sol z k) ≤ ceiling*t := by
  have step (j : ℕ) : z*(sol z l-sol z (l+j)) ≤ ceiling*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a:=(bounds lo hi (l+j)).2.1
      unfold grad at a
      rw [← Nat.add_assoc]
      push_cast
      linarith
  cases le_total k l with
  | inl e =>
    obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le e
    have mon (j : ℕ) : z*(sol z (k+j)-sol z k)≤0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have a:=(bounds lo hi (k+j)).1
        unfold grad at a
        rw [← Nat.add_assoc]
        linarith
    exact (mon b).trans (mul_nonneg ceiling_pos.le (by positivity))
  | inr e =>
    obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le e
    exact (step b).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega)) ceiling_pos.le)

end
end PetalProbability.Stein
#print axioms PetalProbability.Stein.bounds
#print axioms PetalProbability.Stein.telescope
