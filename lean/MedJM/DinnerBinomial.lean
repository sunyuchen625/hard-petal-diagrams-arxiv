import DinnerThird

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem half (r : ℕ) :
    let t := (1/2:ℝ)^r
    let q := 1-((r.choose 1):ℝ)/2+(r.choose 2:ℝ)/4
    t≤1 ∧ 1-(r.choose 1:ℝ)/2≤t ∧ t≤q ∧ q-t≤(r.choose 3:ℝ)/8 := by
  induction r with
  | zero => norm_num [Nat.choose]
  | succ r ih =>
    simp only [Nat.choose_succ_succ r 2,Nat.choose_succ_succ r 1,Nat.choose_succ_succ r 0,
      Nat.choose_zero_right,Nat.cast_add,Nat.cast_one,pow_succ]
    have z := ih
    dsimp only at z
    obtain ⟨a,b,c,d⟩ := z
    refine ⟨by linarith,by linarith,by linarith,by linarith⟩

def quad (m k : ℕ) := 1-momentRuns m k 1/2+momentRuns m k 2/4

theorem corr_error {k : ℕ} (h : k≤n m) (g : 10≤m) :
    |corr m k-quad m k| ≤ 14*((k:ℝ)+1)^6/(N m)^3 := by
  let Q := fun T : Finset (H m) =>
    1-((runs T).card.choose 1:ℝ)/2+((runs T).card.choose 2:ℝ)/4
  have e : avg (arrays m k) Q=quad m k := by
    simp only [Q,div_eq_inv_mul,Chance.add,Chance.sub,Chance.mul,const (arrays_pos h),
      quad,momentRuns]
  rw [abs_sub_comm,←e,corr,←Chance.sub]
  have a : ∀ T, 0≤Q T-(1/2:ℝ)^(runs T).card :=
    fun T => sub_nonneg.mpr (half _).2.2.1
  rw [abs_of_nonneg (lower (fun T _ => a T))]
  refine (mono (s:=arrays m k) (fun T _ => (half (runs T).card).2.2.2)).trans ?_
  simp only [div_eq_inv_mul,Chance.mul]
  have t := mul_le_mul_of_nonneg_left (third h g) (by norm_num : (0:ℝ)≤8⁻¹)
  unfold momentRuns at t
  exact t.trans_eq (by ring)

theorem fall1 (k : ℕ) : fall k 1=(k:ℝ) := by simp [fall]
theorem fall_step {j : ℕ} (a : j≤n m) :
    fall (n m) (j+1)=(N m-j)*fall (n m) j := by
  simp only [fall,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub a,size]

theorem first_final {k : ℕ} (h : k≤n m) :
    momentRuns m k 1=fall k 2/(N m-1) := by
  have t : 1≤n m := by unfold n;omega
  rw [first_exact h,percent,fall_step t,fall1,size,Nat.cast_one]
  have w : 0<N m-1 := by unfold N;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have z := positive m
  field_simp

theorem second_final {k : ℕ} (h : k≤n m) :
    momentRuns m k 2=(fall k 3+fall k 4/2)/((N m-1)*(N m-2)) := by
  have r : 3≤n m := by unfold n;omega
  have u : 2≤n m := by omega
  have t : 1≤n m := by omega
  rw [second_exact h,percent,percent,fall_step r,fall_step u,fall_step t,fall1,size]
  push_cast
  have z : 5≤N m := by unfold N;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have a : 0<N m-1 := by linarith
  have b : 0<N m-2 := by linarith
  have c : 0<N m-3 := by linarith
  have d := positive m
  field_simp

end
end PetalProbability.Dinner
