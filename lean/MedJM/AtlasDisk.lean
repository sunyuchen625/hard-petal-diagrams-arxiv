import AtlasTransfer

/-! Passing to the support disk. The hypothesis about the global
map is just that it fixes the other disk. Regularity in the support
coordinates is derived from the two-way graph certificate. -/
namespace HardPetal.Atlas
open AmbientTriangle AmbientTriangle.Disk Fill Set
noncomputable section

variable {S : Type*} [TopologicalSpace S]

structure Patch (c : Placement S) where
  loc : Q → S
  rest : Q → S
  cont : Continuous loc
  cout : Continuous rest
  embed : Function.Injective loc
  chart : Fits c sq loc
  meet : ∀ x, loc x ∈ range rest ↔ border x
  covers : ∀ x, x ∈ range loc ∨ x ∈ range rest

variable {c : Placement S} {h : S ≃ₜ S} {u : Patch c}

def Fixed (u : Patch c) (h : S ≃ₜ S) := ∀ y, h (u.rest y)=u.rest y

theorem Fixed.symm (f : Fixed u h) : Fixed u h.symm :=
  fun x => h.symm_apply_eq.mpr (f x).symm

theorem Fixed.edge (f : Fixed u h) {p : Q} (a : border p) : h (u.loc p) = u.loc p := by
  obtain ⟨x,t⟩ := (u.meet _).mpr a
  rw [←t,f x]

theorem Fixed.preserves (f : Fixed u h) (x : Q) : h (u.loc x) ∈ range u.loc := by
  rcases u.covers (h (u.loc x)) with a|⟨y,b⟩
  · exact a
  · exact ⟨x,(h.injective (b.symm.trans (f y).symm)).trans b⟩

def within (f : Fixed u h) (x : Q) : Q := (f.preserves x).choose
theorem atLoc (f : Fixed u h) (x : Q) : u.loc (within f x) = h (u.loc x) :=
  (f.preserves x).choose_spec

theorem withinPL (f : Fixed u h) (r : Regular c h) : Bi sq (sq ∘ within f) := by
  have onto : Function.Surjective (within f) := by
    intro x
    refine ⟨within f.symm x,u.embed ?_⟩
    rw [atLoc,atLoc,h.apply_symm_apply]
  have inChart : Bi sq (tag c ∘ u.loc ∘ within f) :=
    (r.onRange u.chart).eq (fun _ => rfl) (fun x => congrArg (tag c) (atLoc f x).symm)
  have one : Function.Injective (within f) := by
    intro x y e
    have k := congrArg u.loc e
    rw [atLoc,atLoc] at k
    exact u.embed (h.injective k)
  exact inChart.trans (u.chart.flip.reparam onto)
    ((tag_inj c).comp (u.embed.comp one))

open Classical in
def plane (f : Fixed u h) (p : Point) : Point :=
  if m : box 1 p then (within f ⟨p,m⟩).val else p

theorem atPlane (f : Fixed u h) (x : Q) : plane f x.val = (within f x).val :=
  dite_eq_left x.property

theorem half (f : Fixed u h) (r : Regular c h) : Half (plane f) (plane f.symm) := by
  refine ⟨?_,?_,?_,recover (withinPL f r).fwd (atPlane f)⟩
  · intro p m
    rw [plane,dite_eq_left m]
    exact (within f _).property
  · intro p m
    rw [atPlane f ⟨p,m⟩,atPlane]
    have e : within f.symm (within f ⟨p,m⟩)=⟨p,m⟩ := by
      apply u.embed
      rw [atLoc,atLoc,h.symm_apply_apply]
    rw [e]
  · intro p m b
    rw [plane,dite_eq_left m]
    have e : within f ⟨p,m⟩=⟨p,m⟩ := u.embed ((atLoc _ _).trans (f.edge b))
    rw [e]

end
end HardPetal.Atlas
#print axioms HardPetal.Atlas.half
