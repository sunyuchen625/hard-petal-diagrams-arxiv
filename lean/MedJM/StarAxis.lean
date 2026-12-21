import StarLocal

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

/-- A change of axes in the plane with determinant one. The second
coordinate will be strictly negative on every alternately signed ray. -/
structure Axes where
  a : ℝ
  b : ℝ
  nz : b ≠ 0

def Axes.act (m : Axes) (P : Petal.Plane) : Petal.Plane :=
  (-P.2/m.b,m.a*P.2+m.b*P.1)

theorem Axes.det (m : Axes) (P Q : Petal.Plane) :
    Petal.det (m.act P) (m.act Q)=Petal.det P Q := by
  have h := m.nz
  simp only [Petal.det,act]
  field_simp
  ring

theorem Axes.mul (m : Axes) (r : ℝ) (P : Petal.Plane) :
    m.act (r • P)=r • m.act P := by
  ext <;> simp [act] <;> ring

theorem Axes.injective (m : Axes) : Function.Injective m.act := by
  intro P Q h
  have q := (div_left_inj₀ m.nz).mp (show -P.2/m.b = -Q.2/m.b from congrArg Prod.fst h)
  have z := neg_inj.mp q
  have u : m.a*P.2+m.b*P.1=m.a*Q.2+m.b*Q.1 := congrArg Prod.snd h
  rw [z,add_right_inj] at u
  exact Prod.ext (mul_left_cancel₀ m.nz u) z

def Fits (m : Axes) (n : ℕ) (L : ℕ → Petal.Plane) :=
  ∀ i<2*n+1, (m.act (signed L i)).2<0

/-- Take a positive combination of the two supporting linear forms.
One of two choices avoids a zero shear coefficient. -/
theorem select (p : 0<det P Q) : ∃ m : Axes,
    ∀ Z, (0<det P Z ∧ 0≤det Z Q) ∨ (0≤det P Z ∧ 0<det Z Q) → (m.act Z).2<0 := by
  have h : ∃ c₀ : ℝ, 0<c₀ ∧ c₀*P.2-Q.2≠0 := by
    by_cases k : P.2=Q.2
    · refine ⟨2,by norm_num,?_⟩
      intro f
      have x : P.2=0 := by linarith
      rw [det,←k,x] at p
      linarith
    exact ⟨1,zero_lt_one,by simpa using sub_ne_zero.mpr k⟩
  obtain ⟨c,g,u⟩ := h
  refine ⟨⟨Q.1-c*P.1,c*P.2-Q.2,u⟩,fun Z e => ?_⟩
  suffices 0<c*det P Z+det Z Q by
    simp only [Axes.act]
    unfold det at this
    linarith
  rcases e with a|a
  · exact add_pos_of_pos_of_nonneg (mul_pos g a.1) a.2
  exact add_pos_of_nonneg_of_pos (mul_nonneg g.le a.1) a.2

theorem axes {L : ℕ → Petal.Plane} (a : 1≤n) (w : Increasing n L) :
    ∃ m, Fits m n L := by
  have s := w 0 (2*n) (by omega) (by omega)
  obtain ⟨m,k⟩ := select s
  refine ⟨m,fun i u => k _ ?_⟩
  by_cases e : i=0
  · subst i
    exact .inr ⟨by simp [Petal.det],s⟩
  refine .inl ⟨w 0 _ (by omega) u,?_⟩
  rcases (show i≤2*n by omega).eq_or_lt with rfl|v
  · simp [Petal.det]
  exact (w _ _ v (by omega)).le


end
end HardPetal.Petal.Fill.Star
