import CapMinimum

namespace HardPetal.Petal.Fill.Roof
open AmbientTriangle Vertical Warp Set Board PetalProjection
noncomputable section
variable {A B C X Y Z : V} {F U D E : Set V} {x y z r t : ℝ}

/-- One affine roof above Q and below P, with X strictly above it.
The height coordinate in this chart is y. -/
def shadow (a b c : ℝ) (P : V) := a*P.1+b*P.2.2+c

def Above (X P Q : V) :=
  ∃ a b c, Q.2.1 ≤ shadow a b c Q ∧ shadow a b c P ≤ P.2.1 ∧ shadow a b c X < X.2.1

def High (X : V) (U F : Set V) := ∀ P∈U, ∀ Q∈F, Above X P Q

def patch (P : V) : Mark := ⟨P.1,P.2.2,0,P.2.1⟩

def strip (A B : V) : Strip := ⟨patch A,patch B⟩

theorem on_strip (A B : V) (p : Mark) :
    On (strip A B) p ↔ ∃ P∈arc A B, p=patch P := by
  rcases A with ⟨a,b,c⟩
  rcases B with ⟨i,j,k⟩
  constructor
  · rintro ⟨t,f,g,rfl⟩
    refine ⟨_,interp.mpr ⟨t,f,g,rfl⟩,?_⟩
    simp [atPos,strip,patch]
  rintro ⟨P,h,rfl⟩
  obtain ⟨t,f,g,rfl⟩ := interp.mp h
  exact ⟨t,f,g,by simp [atPos,strip,patch]⟩

def Fits (U F : Set V) := ∀ P∈U, ∀ Q∈F, view P=view Q → P=Q

theorem majorant (ok : Fits (arc A B) (arc Y Z)) :
    ∃ a b c, (∀ Q∈arc Y Z, Q.2.1 ≤ shadow a b c Q) ∧
             (∀ P∈arc A B, shadow a b c P ≤ P.2.1) := by
  have k : Compatible (strip Y Z) (strip A B) := by
    intro p q h g
    obtain ⟨Q,s,rfl⟩ := (on_strip Y Z p).mp h
    obtain ⟨P,t,rfl⟩ := (on_strip A B q).mp g
    intro a b
    have := ok P t Q s (Prod.ext (Eq.symm b) (Eq.symm a))
    subst P
    exact ⟨fun _ => le_rfl,fun f => (lt_irrefl _ f).elim⟩
  obtain ⟨L,i,j⟩ := separates k
  refine ⟨L.a,L.b,L.d,?_,?_⟩
  · intro Q s
    simpa [patch,Vertical.Plane.val,shadow] using i _ ((on_strip Y Z _).mpr ⟨Q,s,rfl⟩)
  intro P s
  simpa [patch,Vertical.Plane.val,shadow] using j _ ((on_strip A B _).mpr ⟨P,s,rfl⟩)


theorem High.restrict (h : High X U F) (a : D⊆U) (b : E⊆F) : High X D E :=
  fun p d q e => h p (a d) q (b e)

theorem together {p q : ℝ → Prop}
    (h : ∃ a, ∀ b>a, p b) (k : ∃ a, ∀ b>a, q b) :
    ∃ a, ∀ b>a, p b ∧ q b := by
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := k
  exact ⟨max a b,fun c d => ⟨u c (lt_of_le_of_lt (le_max_left ..) d),
    v c (lt_of_le_of_lt (le_max_right ..) d)⟩⟩

/-- A whole polygonal exterior can be protected by taking the height
sufficiently large at *any* prescribed position in the plane. -/
theorem threshold (a : Poly U) (b : Poly F) (f : Fits U F) (x z : ℝ) :
    ∃ c, ∀ h>c, High (x,h,z) U F := by
  induction a with
  | empty => exact ⟨0,fun _ _ _ t => t.elim⟩
  | join _ _ i j =>
    obtain ⟨c,w⟩ := together (i fun p m => f p (.inl m)) (j fun p m => f p (.inr m))
    exact ⟨c,fun h s p g => g.elim ((w h s).1 p) ((w h s).2 p)⟩
  | line A B =>
    induction b with
    | empty => exact ⟨0,fun _ _ _ _ _ t => t.elim⟩
    | @line Y Z =>
      obtain ⟨a,b,c,i,j⟩ := majorant f
      exact ⟨a*x+b*z+c,fun _ g p t q u => ⟨a,b,c,i q u,j p t,g⟩⟩
    | join _ _ i j =>
      obtain ⟨c,w⟩ := together (i fun p s q g => f p s q (.inl g))
        (j fun p s q g => f p s q (.inr g))
      exact ⟨c,fun h s p t q g => g.elim ((w h s).1 p t q) ((w h s).2 p t q)⟩


end
end HardPetal.Petal.Fill.Roof
