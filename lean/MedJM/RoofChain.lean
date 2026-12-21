import RoofRays

namespace HardPetal.Petal.Fill.Roof
open AmbientTriangle Vertical Warp Set Board PetalProjection
noncomputable section
variable {A B C X Y Z : V} {F U D E : Set V} {x y z r t : ℝ}

/-- A simple projected polygonal arc with its original arbitrary heights.
P records an optional condition on its elementary edges. No filling is
part of an arc. -/
inductive Chain (P : V → V → Prop) : V → V → Set V → Prop
  | edge (A B : V) (ne : view A≠view B) (test : P A B) : Chain P A B (arc A B)
  | append {A B C : V} {U D : Set V} (l : Chain P A C U) (r : Chain P C B D)
      (meet : Seam U D {C}) : Chain P A B (U∪D)

abbrev Plain := Chain fun _ _ => True
abbrev Ready (X : V) := Chain fun A B => area A B X≠0

variable {P : V → V → Prop}

theorem Chain.poly (d : Chain P A B U) : Poly U := by
  induction d with
  | edge => exact .line ..
  | append _ _ _ i j => exact .join i j

theorem Chain.ends (d : Chain P A B U) : A∈U ∧ B∈U := by
  induction d with
  | edge => exact ⟨left_mem_segment ..,right_mem_segment ..⟩
  | append _ _ _ i j => exact ⟨.inl i.1,.inr j.2⟩

theorem Chain.different (d : Chain P A B U) : view A≠view B := by
  induction d with
  | edge _ _ ne => exact ne
  | append l r h i _ =>
    intro e
    exact i (congrArg view ((h _ l.ends.1 _ r.ends.2 e).2 : _ = _))

theorem Chain.single (d : Chain P A B U) : InjOn view U := by
  induction d with
  | edge _ _ ne => exact line_graph ne
  | append _ _ s i j => exact join_graph i j (fun a f b g k => (s a f b g k).1)

theorem Chain.fits (d : Chain P A B U) : Fits U U :=
  fun _ u _ v => d.single u v

theorem first_misses (d : Chain P A C U) (s : Seam U D {C}) : A∉D :=
  fun t => d.different (congrArg view ((s _ d.ends.1 _ t rfl).2 : A=C))

theorem of_cap (h : Cap A B U D) : Plain A B U := by
  induction h with
  | edge e => exact .edge _ _ e True.intro
  | node _ l r s _ _ i j => exact .append i j (fun p a q b => s p (l.chain a) q (r.chain b))

theorem reversed_area : area X B A = -area A B X := by unfold area;ring

theorem generic (k : view A≠view B) :
    ∃ c, ∀ x>c, ∃ d, ∀ z>d, ∀ h, area A B (x,h,z) ≠ 0 := by
  refine ⟨A.1,fun x g => ?_⟩
  by_cases e : B.1=A.1
  · have j : B.2.2 ≠ A.2.2 := fun q => k (Prod.ext q.symm e.symm)
    exact ⟨0,fun z _ h => by
      simpa [area,e] using mul_ne_zero (sub_ne_zero.mpr j) (sub_ne_zero.mpr g.ne')⟩
  let c := (B.2.2-A.2.2)*(x-A.1)
  let b := B.1-A.1
  refine ⟨c/b + A.2.2,fun z l h f => ?_⟩
  have p : c=b*(z-A.2.2) := sub_eq_zero.mp f
  have q : b≠0 := sub_ne_zero.mpr e
  rw [p,mul_div_cancel_left₀ _ q] at l
  linarith


end
end HardPetal.Petal.Fill.Roof
