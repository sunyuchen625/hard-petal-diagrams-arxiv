import StarEnds

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

theorem projected {f : V → V} (l : Uniform f)
    (a : ∀ {p q}, view (f p)=view (f q) → view p=view q) (h : Plain X A U) :
    Plain (f X) (f A) (f '' U) := by
  induction h with
  | edge x y ne =>
    rw [l x y];exact .edge _ _ (fun e => ne (a e)) True.intro
  | @append _ _ c _ _ _ _ meet i j =>
    rw [image_union]
    refine .append i j ?_
    rintro _ ⟨x,s,rfl⟩ _ ⟨y,t,rfl⟩ e
    obtain ⟨g,k⟩ := meet x s y t (a e)
    exact ⟨congrArg f g,congrArg f (show x=c from k)⟩

namespace Raw
variable (p : Raw n K) {m : Axes}

theorem rays (k : Fits m n p.L) :
    (p.germs k).allArms=m.chart n p.center '' strokes n p.center p.height p.left p.right := by
  simp only [Germs.allArms,strokes,image_iUnion]
  apply iUnion_congr;intro i
  apply iUnion_congr;intro u
  change arc _ ((p.germs k).out i 0) ∪ arc _ ((p.germs k).out i 1) = _
  rw [p.left_eq k u,p.right_eq k u,((p.germs k).point_zero i).1,
    ((p.germs k).point_zero i).2,image_union,m.line n p.center,m.line n p.center,top,top]
  rfl

def boundary (k : Fits m n p.L) : Boundary n (m.chart n p.center '' K) where
  count := p.count
  g := p.germs k
  curve i := m.chart n p.center '' p.outer i
  simple i l := by
    rw [left_eq _ _ l,right_eq _ _ l]
    exact projected (m.line n p.center) (m.in_plane n p.center) (p.simple i l)
  apart i u j v a := by
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨y,f,rfl⟩,rfl⟩ ⟨_,⟨z,g,rfl⟩,e⟩
    exact Roof.away (p.apart i u j v a) f g (m.in_plane _ _ e.symm)
  meet i l := by
    rw [left_eq _ _ l,right_eq _ _ l,rays]
    rintro _ ⟨x,f,rfl⟩ _ ⟨y,g,rfl⟩ e
    obtain ⟨a,b⟩ := p.touch i l x f y g (m.in_plane _ _ e)
    refine ⟨congrArg _ a,?_⟩
    rcases b with b|b
    · exact .inl (congrArg _ b)
    exact .inr (congrArg _ (show x=p.right i from b))
  trace := by
    refine (congrArg (fun F => m.chart n p.center '' F) p.trace).trans ?_
    simp only [image_union,image_iUnion,rays]

theorem exists_chart (p : Raw n K) :
    ∃ m : Axes, Fits m n p.L :=
  axes p.count p.ordered

theorem normalize (p : Raw n K) : Iso K (Petal.curve p.word) := by
  obtain ⟨m,h⟩ := p.exists_chart
  exact (m.iso n p.center p.poly).trans (p.boundary h).standard
end Raw


end
end HardPetal.Petal.Fill.Star
