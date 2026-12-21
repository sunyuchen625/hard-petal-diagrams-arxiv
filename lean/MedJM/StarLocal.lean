import StarSectors

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

def Increasing (n : ℕ) (L : ℕ → Petal.Plane) :=
  ∀ i j, i<j → j<2*n+1 → 0<det (signed L i) (signed L j)

variable {L R : ℕ → Petal.Plane}

theorem across (w : Increasing n L) (a : i<2*n) (b : j<2*n+1)
    (h : i≠j) (d : i+1≠j) :
    0<det (signed L i) (signed L j)*det (signed L (i+1)) (signed L j) := by
  rcases lt_or_gt_of_ne h with u|u
  · exact mul_pos (w i j u b) (w (i+1) j (by omega) b)
  rw [det_swap _ (signed L j),det_swap (signed L (i+1)),neg_mul_neg]
  exact mul_pos (w _ _ u (by omega)) (w _ _ (by omega) (by omega))

theorem ordered {n : ℕ} (a : 1≤n) (w : Increasing n L)
    (h : ∀ i<2*n+1, ∃ c : ℝ, 0<c ∧ R i=(-c) • L ((i+1)%(2*n+1))) :
    Neighbors n L R := by
  refine ⟨h,?_,?_⟩
  · intro i u
    obtain ⟨c,g,e⟩ := h i u
    rw [e,show det (L i) (-c • L ((i+1)%(2*n+1))) =
        c*(-det (L i) (L ((i+1)%(2*n+1)))) by simp [det];ring]
    apply mul_pos g
    rcases (show i≤2*n by omega).eq_or_lt with rfl|v
    · rw [Nat.mod_self,det_swap,neg_neg]
      have q := w 0 (2*n) (by omega) u
      simpa [signed,sign] using q
    rw [Nat.mod_eq_of_lt (by omega)]
    have q := w i (i+1) (by omega) (by omega)
    rw [signed,signed,det_mul,flip_sign,mul_neg,sign_sq] at q
    simpa using q
  intro i u j v x y
  obtain ⟨c,g,e⟩ := h i u
  rw [e,show det (-c • L ((i+1)%(2*n+1))) (L j) =
      -c*det (L ((i+1)%(2*n+1))) (L j) by simp [det];ring]
  rcases (show i≤2*n by omega).eq_or_lt with rfl|b
  · rw [Nat.mod_self] at y ⊢
    have k := w 0 j (by omega) v
    have l := w j (2*n) (by omega) u
    rw [signed,signed,det_mul] at k l
    rw [det_swap (L (2*n))]
    have z := mul_pos g (mul_pos k l)
    simp only [show sign (2*n)=1 by simp [sign],show sign 0=1 by simp [sign]] at z
    convert z using 1
    linear_combination -c*det (L 0) (L j)*det (L j) (L (2*n))*sign_sq j
  rw [Nat.mod_eq_of_lt (by omega)] at y ⊢
  have q := across w b v x.symm y.symm
  rw [signed,signed,signed,det_mul,det_mul,flip_sign] at q
  convert mul_pos g q using 1
  linear_combination c*det (L i) (L j)*det (L (i+1)) (L j)*
    ((sign j*sign j)*sign_sq i + sign_sq j)


end
end HardPetal.Petal.Fill.Star
