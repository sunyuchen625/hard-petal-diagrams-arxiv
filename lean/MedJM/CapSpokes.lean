import CapGraph

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {f : Paint} {d : Labels} {u v : V}

theorem spoke_ray (h : 1≤n) (l : i<2*n+1) (p : Pencil n d)
    (a : u∈spoke n d f i) :
    ∃ r∈Icc (0:ℝ) 1, ∃ t : ℝ, (t=0 ∨ t=1) ∧
      relation n d (slope n) u.1 u.2.2 (ray n i r t).1 ∧
      u.1-n=(ray n i r t).2 ∧ u.2.1=color f i r t ∧ (u.1=n → u.2.2=0) := by
  have lin (r x d : ℝ) :
      blend r 0 ((x-n)*d)=(blend r n x-n)*d := by unfold blend;ring
  rcases a with b|b
  · obtain ⟨r,m,k,rfl⟩ := interp.mp b
    refine ⟨r,⟨m,k⟩,0,.inl rfl,?_,?_,?_,?_⟩
    · have eq : (ray n i r 0).1=(blend r n ((fan n).a i)-n)*slope n i := by
        simp [ray,tip,Fan.outerZ,fan,blend];ring
      simp only [eq,lin]
      exact on_line p (pencil n) h l.le _
    · simp [ray,tip,Fan.outerX,blend];ring
    · simp [color,blend]
    intro x
    dsimp only at x ⊢;rw [lin,x,sub_self,zero_mul]
  obtain ⟨r,m,k,rfl⟩ := interp.mp b
  refine ⟨r,⟨m,k⟩,1,.inr rfl,?_,?_,?_,?_⟩
  · have eq : (ray n i r 1).1=(blend r n ((fan n).b i)-n)*slope n (i+1) := by
      simp [ray,tip,Fan.outerZ,fan,blend];ring
    simp only [eq,lin]
    exact on_line p (pencil n) h l _
  · simp [ray,tip,Fan.outerX,blend];ring
  · simp [color,blend]
  intro x
  dsimp only at x ⊢;rw [lin,x,sub_self,zero_mul]

theorem spokes_single (h : 1≤n) (p : Pencil n d) (a : u∈spokeSet n d f)
    (b : v∈spokeSet n d f) (m : view u=view v) (g : u.1≠n) : u=v := by
  obtain ⟨i,l,c⟩ := mem_iUnion₂.mp a
  obtain ⟨j,k,e⟩ := mem_iUnion₂.mp b
  obtain ⟨r,⟨s,_⟩,t,d₁,m₁,x₁,y₁,_⟩ := spoke_ray h l p c
  obtain ⟨q,⟨w,_⟩,z,d₂,m₂,x₂,y₂,_⟩ := spoke_ray h k p e
  simp only [view,Prod.mk.injEq] at m
  rw [←m.1,←m.2] at m₂
  have eq : ray n i r t=ray n j q z := Prod.ext
    (le_antisymm ((relation_le p (pencil n) m₁ m₂).mp le_rfl)
      ((relation_le p (pencil n) m₂ m₁).mp le_rfl)) (by rw [←x₁,←x₂,m.2])
  have u₁ : 0<r := s.lt_of_ne (by rintro rfl;rw [ray_zero] at x₁;exact g (sub_eq_zero.mp x₁))
  have u₂ : 0<q := w.lt_of_ne (by rintro rfl;rw [eq,ray_zero] at x₁;exact g (sub_eq_zero.mp x₁))
  have c₁ : t∈Icc (0:ℝ) 1 := by rcases d₁ with rfl|rfl <;> simp
  have c₂ : z∈Icc (0:ℝ) 1 := by rcases d₂ with rfl|rfl <;> simp
  obtain ⟨rfl,rfl,rfl⟩ := radial h l k u₁ u₂ c₁.1 c₁.2 c₂.1 c₂.2 eq
  exact Prod.ext m.2 (Prod.ext (y₁.trans y₂.symm) m.1)

end
end HardPetal.Petal.Fill
