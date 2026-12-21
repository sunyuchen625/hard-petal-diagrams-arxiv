import RoofSummit

namespace HardPetal.Petal.Fill.Roof
open AmbientTriangle Vertical Warp Set Board PetalProjection
noncomputable section
variable {A B C X Y Z : V} {F U D E : Set V} {x y z r t : ℝ}

/-- Move the second endpoint of a spoke along a polygonal line while
keeping the rest of the diagram fixed at each elementary step. -/
theorem sweep (c : Ready X A B U) (h : High X U U) (f : Poly F)
    (a : ∀ Y∈F, Y∈cone X U → Y=X ∨ Y=B) :
    Iso (F ∪ (arc X A ∪ U)) (F ∪ arc X B) := by
  induction c generalizing F with
  | edge _ _ _ k =>
    exact triangle (by rw [reversed_area];exact neg_ne_zero.mpr k) f
      (fun p m g => a p m (cone_turn g))
  | @append A B C U D l r s i j =>
    have u : High X U D := h.restrict subset_union_left subset_union_right
    have p : ∀ Y∈F∪D, Y∈cone X U → Y=X ∨ Y=C := by
      rintro Y (m|m) k
      · rcases a Y m (cone_mono subset_union_left k) with t|rfl
        · exact .inl t
        exact .inr (joint u s r.ends.2 k)
      exact .inr (joint u s m k)
    have step := i (h.restrict subset_union_left subset_union_left) (f.join r.poly) p
    have last := j (h.restrict subset_union_right subset_union_right) f
      (fun Y m e => a Y m (cone_mono subset_union_right e))
    rw [show F∪D∪(arc X A∪U) = F∪(arc X A∪(U∪D)) by ac_rfl,
      show F∪D∪arc X C=F∪(arc X C∪D) by ac_rfl] at step
    exact step.trans last


theorem lift (c : Ready X A B U) (h : High X U U) (f : Poly F)
    (a : ∀ Y∈F, Y∈cone X U → Y=A ∨ Y=B) :
    Iso (F∪U) (F∪(arc A X∪arc X B)) := by
  induction c generalizing F with
  | edge _ _ _ k =>
    exact (triangle k f (fun p m g => a p m (cone_triangle g))).symm
  | @append A B C U D l r s i _ =>
    have u : High X U D := h.restrict subset_union_left subset_union_right
    have p : ∀ Y∈F∪D, Y∈cone X U → Y=A ∨ Y=C := by
      rintro Y (m|m) k
      · rcases a Y m (cone_mono subset_union_left k) with t|rfl
        · exact .inl t
        exact .inr (joint u s r.ends.2 k)
      exact .inr (joint u s m k)
    have step := i (h.restrict subset_union_left subset_union_left) (f.join r.poly) p
    have e := first_misses l s
    have m : ∀ Y∈F∪arc A X, Y∈cone X D → Y=X ∨ Y=B := by
      rintro Y (j|j) k
      · rcases a Y j (cone_mono subset_union_right k) with rfl|t
        · exact (e ((h.restrict subset_union_right subset_union_left).clear l.ends.1 k)).elim
        exact .inr t
      obtain ⟨Q,b,y⟩ := k
      rw [arc,segment_symm] at j
      rcases h.rays (.inl l.ends.1) (.inr b) j y with t|rfl
      · exact .inl t
      exact (e b).elim
    have last := sweep r (h.restrict subset_union_right subset_union_right)
      (f.join (.line ..)) m
    rw [show F∪D∪U=F∪(U∪D) by ac_rfl,
      show F∪D∪(arc A X∪arc X C)=F∪arc A X∪(arc X C∪D) by ac_rfl] at step
    rw [union_assoc F (arc A X) (arc X B)] at last
    exact step.trans last

theorem free (h : High X U F) (m : Seam U F {A,B}) :
    ∀ Y∈F, Y∈cone X U → Y=A ∨ Y=B :=
  fun Y z s => (m Y (h.clear z s) Y z rfl).2

/-- An ambient PL replacement with no disk, triangulation or isotopy
in the input. The two projection conditions concern only the exterior. -/
theorem replace (c : Plain A B U) (f : Poly F) (a : Seam U F {A,B})
    (b : Seam (arc A B) F {A,B}) : Iso (F∪U) (F∪arc A B) := by
  obtain ⟨X,z⟩ := summit c f (fun _ p _ q e => (a _ p _ q e).1) (fun _ p _ q e => (b _ p _ q e).1)
  exact (lift z.chain z.internal f (free z.external a)).trans
    (triangle z.triangle f fun p g k => free z.chord b p g (cone_triangle k))


end
end HardPetal.Petal.Fill.Roof
