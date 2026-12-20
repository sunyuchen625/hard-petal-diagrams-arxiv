import Moments

/-! The fourth Bonferroni inequality, including the small matching
sizes, and no assumption that the conditioning event is nonempty. -/
namespace PetalProbability.Match
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {F : Finset α} {R : Finset ℕ} {π : α → ℕ → ℕ}
variable {l r : ℕ}

def ratio (r j : ℕ) : ℝ :=
  ((r-j).descFactorial j : ℝ) / (j.factorial * (den r j : ℝ))

private theorem simplify_ratio (k : ℕ) :
    (ratio (k+8) 1 = 1) ∧
    (ratio (k+8) 2 = ((k:ℝ)+6)/(2*(k+7))) ∧
    (ratio (k+8) 3 = ((k:ℝ)+4)/(6*(k+7))) ∧
    (ratio (k+8) 4 = ((k:ℝ)+4)*(k+2)/(24*(k+7)*(k+5))) := by
  have r1 : 0 < (k:ℝ)+1 := by positivity
  have r3 : 0 < (k:ℝ)+3 := by positivity
  have r5 : 0 < (k:ℝ)+5 := by positivity
  have r7 : 0 < (k:ℝ)+7 := by positivity
  norm_num [ratio,den,Nat.descFactorial,Nat.factorial,Nat.add_sub_assoc]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem fourth (hr : 4≤r) (even : r%2=0) :
    1-ratio r 1+ratio r 2-ratio r 3+ratio r 4 ≤ 3/8 := by
  rcases show r=4 ∨ r=6 ∨ r=r-8+8 from by omega with h|h|h
  · subst r; norm_num [ratio,den,Nat.descFactorial,Nat.factorial]
  · subst r; norm_num [ratio,den,Nat.descFactorial,Nat.factorial]
  obtain ⟨k,rfl⟩ : ∃ k, r=k+8 := ⟨r-8,h⟩
  obtain ⟨a,b,c,d⟩:=simplify_ratio k
  rw [a,b,c,d]
  obtain ⟨eq,lt⟩:=matching_fraction (r:=(k:ℝ)+8) (by have := Nat.cast_nonneg (α:=ℝ) k; linarith)
  have := eq.trans_lt lt
  convert this.le using 1; ring

theorem Uniform.proportion (h : Uniform F π R) (inc : ∀ i<R.card, l+i ∈ R) (j : ℕ) :
    (moment F π l R.card j : ℝ) = F.card * ratio R.card j := by
  have a : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos _
  have b : (0:ℝ)<den R.card j := by exact_mod_cast den_pos _ _
  have t : (moment F π l R.card j:ℝ) * (den R.card j:ℝ) =
      (F.card:ℝ) * (R.card-j).choose j := by exact_mod_cast h.moment_eq inc j
  rw [ratio,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp
  exact t

private theorem four (k : ℕ) :
    (if k=0 then 1 else 0) + k.choose 1 + k.choose 3 ≤
    1 + k.choose 2 + k.choose 4 := by
  cases k with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_ne_zero,↓reduceIte,zero_add,Nat.choose_succ_succ,Nat.choose_zero_right]
    change 1+k.choose 1 + (k.choose 2+k.choose 3) ≤
      1+(k.choose 1+k.choose 2)+(k.choose 3+k.choose 4)
    omega

theorem zero_bound (F : Finset α) (π : α → ℕ → ℕ) (l r : ℕ) :
    (F.filter fun p => hits (π p) l r=0).card + moment F π l r 1 + moment F π l r 3 ≤
      F.card + moment F π l r 2 + moment F π l r 4 := by
  have h := sum_le_sum (s:=F) (fun p _ => four (hits (π p) l r))
  simpa only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,moment] using h

theorem Uniform.avoid (h : Uniform F π R) (inc : ∀ i<R.card, l+i ∈ R)
    (hr : 4≤R.card) (even : R.card%2=0) :
    ((F.filter fun p => hits (π p) l R.card=0).card:ℝ) ≤ 3/8*F.card := by
  have b := Nat.cast_le (α:=ℝ) |>.mpr (zero_bound F π l R.card)
  simp only [Nat.cast_add,h.proportion inc] at b
  have t:=mul_le_mul_of_nonneg_left (fourth hr even) (Nat.cast_nonneg (α:=ℝ) F.card)
  linarith

end
end PetalProbability.Match
#print axioms PetalProbability.Match.Uniform.avoid
