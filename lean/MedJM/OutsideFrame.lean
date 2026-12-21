import StarSpectrum

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

def x (F P : Plane) : ℝ := det F P
def y (F P : Plane) : ℝ := F.1*P.1+F.2*P.2

theorem cx (F : Plane) : Continuous (x F) := by unfold x det; fun_prop
theorem cy (F : Plane) : Continuous (y F) := by unfold y; fun_prop

theorem positive (f : F≠0) : 0<y F F := by
  unfold y
  by_cases h : F.1=0
  · have k : F.2≠0 := fun k => f (Prod.ext h k)
    rw [h,zero_mul,zero_add]
    exact mul_self_pos.mpr k
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem xmix (F P Q : Plane) (t : ℝ) :
    x F ((1-t) • P + t • Q)=blend t (x F P) (x F Q) := by
  simp [x,det,blend];ring

theorem ymix (F P Q : Plane) (t : ℝ) :
    y F ((1-t) • P + t • Q)=blend t (y F P) (y F Q) := by
  simp [y,blend];ring

theorem separate (f : F≠0) (h : x F P=x F Q) (l : y F P=y F Q) : P=Q := by
  apply Prod.ext
  · apply mul_left_cancel₀ (positive f).ne'
    unfold x det at h
    unfold y at *
    linear_combination F.1*l - F.2*h
  apply mul_left_cancel₀ (positive f).ne'
  unfold x det at h
  unfold y at *
  linear_combination F.2*l + F.1*h

theorem projected (A B : V) : view '' arc A B=segment ℝ (view A) (view B) := by
  unfold arc
  rw [segment_eq_image, segment_eq_image, Set.image_image]
  rfl

theorem far (f : F≠0) {r : ℝ} :
    ∃ M : ℝ, ∀ P : Plane, M<‖P‖ → r < |x F P| ∨ r < |y F P| := by
  refine ⟨(|F.1| * r + |F.2| * r)/y F F,fun P h => ?_⟩
  by_contra! t
  apply h.not_ge
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_left t.1 (abs_nonneg F.1)
  have h₂ := mul_le_mul_of_nonneg_left t.2 (abs_nonneg F.2)
  have h₃ := mul_le_mul_of_nonneg_left t.1 (abs_nonneg F.2)
  have h₄ := mul_le_mul_of_nonneg_left t.2 (abs_nonneg F.1)
  have j := positive f
  have u : P.1*y F F=F.1*y F P-F.2*x F P := by unfold x y det;ring
  have v : P.2*y F F=F.1*x F P+F.2*y F P := by unfold x y det;ring
  refine max_le ((le_div_iff₀ j).mpr ?_) ((le_div_iff₀ j).mpr ?_)
  · rw [←abs_of_pos j,←abs_mul,u]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add h₄ h₃
  rw [←abs_of_pos j,←abs_mul,v]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add h₁ h₂

end
end HardPetal.Petal.Fill.Outside
