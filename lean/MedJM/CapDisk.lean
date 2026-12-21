import CapTriangle

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open PetalProjection

def view (p : V) : Plane := (p.2.2,p.1)

/-- The two planar pieces meet only along their designated seam.
All seam points have the same height from either side. -/
def Seam (D E L : Set V) :=
  ∀ x∈D, ∀ z∈E, view x=view z → x=z ∧ x∈L

/-- A triangulated polygon between the distinguished edge AB and
a broken line U. Root the triangulation at AB. For a triangle ABC,
remove it and recurse at AC and CB. The leaves are single edges.
D is the entire lifted polygon, including its interior. -/
inductive Cap : V → V → Set V → Set V → Prop
  | edge {A B : V} (ne : view A≠view B) : Cap A B (arc A B) (arc A B)
  | node {A B C : V} {U W D E : Set V} (nonflat : area A B C≠0)
      (left : Cap A C U D) (right : Cap C B W E)
      (meet : Seam D E {C})
      (first : Seam D (convexTri A B C) (arc A C))
      (last : Seam E (convexTri A B C) (arc C B)) :
      Cap A B (U∪W) (D∪E∪convexTri A B C)

theorem Cap.poly (h : Cap A B U D) : Poly U := by
  induction h with
  | edge => exact .line ..
  | node _ _ _ _ _ _ a b => exact a.join b

theorem Cap.chain (h : Cap A B U D) : U⊆D := by
  induction h with
  | edge => exact Subset.rfl
  | node _ _ _ _ _ _ a b => exact (union_subset_union a b).trans subset_union_left

theorem Cap.base (h : Cap A B U D) : arc A B⊆D := by
  cases h with
  | edge => exact Subset.rfl
  | @node a b c _ _ _ _ _ _ _ _ _ _ =>
    intro x p
    rw [arc,segment_eq_image] at p
    obtain ⟨r,⟨f,g⟩,rfl⟩ := p
    exact .inr ⟨1-r,r,0,sub_nonneg.mpr g,f,le_rfl,by ring,by simp⟩

theorem Cap.ends (h : Cap A B U D) : A∈D ∧ B∈D :=
  ⟨h.base (left_mem_segment ..),h.base (right_mem_segment ..)⟩

theorem Cap.different (h : Cap A B U D) : view A≠view B := by
  cases h with
  | edge ne => exact ne
  | node f =>
    intro e
    simp only [view,Prod.mk.injEq] at e
    exact f (by simp [area,e.1,e.2])

/-- Replace the entire outer boundary by its base while leaving the
rest of the polygonal curve unchanged. -/
theorem Cap.contract (h : Cap A B U D) (p : Poly F)
    (free : ∀ x∈F, x∈D → x=A ∨ x=B) : Iso (F∪U) (F∪arc A B) := by
  induction h generalizing F with
  | edge => exact reflexive (p.join (.line ..))
  | @node a b c u w d e f l r meet _ _ i j =>
    have x : b∉d := by
      intro k
      have := (meet b k b r.ends.2 rfl).2
      exact r.different (congrArg view (show b=c from this).symm)
    have y : a∉e := by
      intro k
      have := (meet a l.ends.1 a k rfl).2
      exact l.different (congrArg view (show a=c from this))
    have m := i (p.join r.poly) (by
      rintro q (g|g) t
      · exact .inl ((free q g (.inl (.inl t))).resolve_right (fun eq => x (eq ▸ t)))
      exact .inr (meet q t q (r.chain g) rfl).2)
    have n := j (p.join (.line a c)) (by
      rintro q (g|g) t
      · exact .inr ((free q g (.inl (.inr t))).resolve_left (fun eq => y (eq ▸ t)))
      exact .inl (meet q (l.base g) q t rfl).2)
    have o := triangle f p (fun q g t => free q g (.inr t))
    simp only [union_assoc] at m n
    rw [union_comm w u,union_comm w (arc a c)] at m
    exact m.trans (n.trans o)

end
end HardPetal.Petal.Fill
