import RoofSweep

namespace HardPetal.Petal.Fill.Roof
open AmbientTriangle Vertical Warp Set Board PetalProjection
noncomputable section
variable {A B C X Y Z : V} {F U D E : Set V} {x y z r t : ℝ}

variable {ι : Type} {l h : ι → V} {a : ι → Set V} {s : Set ι}

/-- Only the two boundary arcs, with no information about the region
between them. -/
def outline (A B : V) (U : Set V) := U ∪ arc A B

theorem away (g : Disjoint (view '' U) (view '' D)) (p : A∈U) (q : B∈D)
    (e : view A=view B) : False :=
  disjoint_left.mp g (mem_image_of_mem view p) ⟨_,q,e.symm⟩

theorem family (fin : s.Finite) (c : ∀ i∈s, Plain (l i) (h i) (a i))
    (sep : ∀ i∈s, ∀ j∈s, i≠j →
      Disjoint (view '' outline (l i) (h i) (a i)) (view '' outline (l j) (h j) (a j)))
    (f : Poly F) (ext : ∀ i∈s, Seam (outline (l i) (h i) (a i)) F {l i,h i}) :
    Iso (F ∪ ⋃ i∈s, a i) (F ∪ ⋃ i∈s, arc (l i) (h i)) := by
  induction s,fin using Set.Finite.induction_on generalizing F with
  | empty => simpa using reflexive f
  | @insert i s t k ih =>
    have e := c i (mem_insert ..)
    have m (j) (g : j∈s) := c j (mem_insert_of_mem i g)
    have v (j) (g : j∈s) := sep i (mem_insert ..) j (mem_insert_of_mem _ g)
      (by rintro rfl;contradiction)
    have w : Seam (outline (l i) (h i) (a i)) (F ∪ ⋃ j∈s, a j) {l i,h i} := by
      rintro x u y (p|p) q
      · exact ext i (mem_insert ..) x u y p q
      obtain ⟨j,b,z⟩ := mem_iUnion₂.mp p
      exact (away (v j b) u (.inl z) q).elim
    have one := replace e (f.join (Poly.finite (F:=a) k (fun j g => (m j g).poly)))
      (fun p z => w p (.inl z)) (fun p z => w p (.inr z))
    have rest := ih m (fun j g u b => sep j (mem_insert_of_mem _ g) u (mem_insert_of_mem _ b))
      (f.join (.line (l i) (h i))) (by
        rintro j g x u y (p|p) q
        · exact ext _ (mem_insert_of_mem i g) _ u y p q
        exact (away (v j g) (.inr p) u q.symm).elim)
    rw [biUnion_insert,biUnion_insert]
    rw [union_assoc,union_comm _ (a i),union_assoc,union_comm _ (arc (l i) (h i))] at one
    simp only [union_assoc] at rest
    exact one.trans rest


end
end HardPetal.Petal.Fill.Roof
