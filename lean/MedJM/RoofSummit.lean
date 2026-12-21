import RoofChain

namespace HardPetal.Petal.Fill.Roof
open AmbientTriangle Vertical Warp Set Board PetalProjection
noncomputable section
variable {A B C X Y Z : V} {F U D E : Set V} {x y z r t : ℝ}

theorem direction (c : Plain A B U) :
    ∃ a, ∀ x>a, ∃ b, ∀ z>b, ∀ h, Ready (x,h,z) A B U := by
  induction c with
  | edge _ _ e =>
    obtain ⟨a,f⟩ := generic e
    refine ⟨a,fun x u => ?_⟩
    obtain ⟨b,g⟩ := f x u
    exact ⟨b,fun z t h => .edge _ _ e (g z t h)⟩
  | append _ _ m i j =>
    obtain ⟨a,f⟩ := together i j
    refine ⟨a,fun x u => ?_⟩
    obtain ⟨b,g⟩ := together (f x u).1 (f x u).2
    exact ⟨b,fun z t h => .append ((g z t).1 h) ((g z t).2 h) m⟩

structure Summit (X A B : V) (U F : Set V) : Prop where
  chain : Ready X A B U
  triangle : area A B X ≠ 0
  internal : High X U U
  external : High X U F
  chord : High X (arc A B) F

/-- The same point serves the entire chain and its replacement. There
is no disjointness requirement between the old arc and the new chord. -/
theorem summit (c : Plain A B U) (f : Poly F) (a : Fits U F) (k : Fits (arc A B) F) :
    ∃ X, Summit X A B U F := by
  obtain ⟨i,g⟩ := together (direction c) (generic c.different)
  obtain ⟨x,hx⟩ := exists_gt i
  obtain ⟨j,s⟩ := together (g x hx).1 (g x hx).2
  obtain ⟨z,hz⟩ := exists_gt j
  obtain ⟨n,t⟩ := together (threshold c.poly c.poly c.fits x z)
    (together (threshold c.poly f a x z) (threshold (.line ..) f k x z))
  obtain ⟨h,e⟩ := exists_gt n
  exact ⟨_,(s z hz).1 h,(s z hz).2 h,(t h e).1,(t h e).2.1,(t h e).2.2⟩

theorem joint (h : High X U D) (s : Seam U D {C}) (z : Y∈D)
    (a : Y∈cone X U) : Y=C :=
  (s _ (h.clear z a) _ z rfl).2

theorem foot (s : Seam U D {C}) (z : Y∈U) (a : Y∈D) : Y=C :=
  (s _ z _ a rfl).2


end
end HardPetal.Petal.Fill.Roof
