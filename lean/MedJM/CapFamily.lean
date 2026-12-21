import CapDisk

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {ι : Type} {l h : ι → V} {a d : ι → Set V} {s : Set ι}

/-- All the disks share one exterior. As each outer arc is removed,
its chord remains part of the exterior for the remaining disks. -/
theorem family (fin : s.Finite) (c : ∀ i∈s, Cap (l i) (h i) (a i) (d i))
    (sep : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (d i) (d j))
    (f : Poly F) (ext : ∀ i∈s, ∀ x∈F, x∈d i → x=l i ∨ x=h i) :
    Iso (F ∪ ⋃ i∈s, a i) (F ∪ ⋃ i∈s, arc (l i) (h i)) := by
  induction s,fin using Set.Finite.induction_on generalizing F with
  | empty => simpa using reflexive f
  | @insert i s t k ih =>
    have e := c i (mem_insert ..)
    have m (j) (g : j∈s) := c j (mem_insert_of_mem i g)
    have v (j) (g : j∈s) := sep i (mem_insert ..) j (mem_insert_of_mem _ g)
      (by rintro rfl;contradiction)
    have one := e.contract (f.join (Poly.finite (F:=a) k (fun j g => (m j g).poly))) (by
      rintro x (u|u) r
      · exact ext i (mem_insert ..) x u r
      obtain ⟨j,b,q⟩ := mem_iUnion₂.mp u
      exact False.elim (disjoint_left.mp (v j b) r ((m j b).chain q)))
    have rest := ih m (fun j g u b => sep j (mem_insert_of_mem _ g) u (mem_insert_of_mem _ b))
      (f.join (.line (l i) (h i))) (by
        rintro j g x (u|u) r
        · exact ext _ (mem_insert_of_mem i g) _ u r
        exact False.elim (disjoint_left.mp (v j g) (e.base u) r))
    rw [biUnion_insert,biUnion_insert]
    rw [union_assoc,union_comm _ (a i),union_assoc,union_comm _ (arc (l i) (h i))] at one
    simp only [union_assoc] at rest
    exact one.trans rest

end
end HardPetal.Petal.Fill
