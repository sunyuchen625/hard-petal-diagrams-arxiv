import RibbonSurface
import RibbonFaces

/-! Transfer to independent realizations, not just the abstract quotient.
The input is local chart data and the incidence test in each surface. -/
namespace HardPetal.Surface
open PetalProjection PetalProjection.Ribbon ReturnGrid Set
noncomputable section

variable {m : ℕ} {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

structure Atlas (t : Dart m → Dart m) (S : Type*) [TopologicalSpace S] where
  draw : Tiles m → S
  patch : ∀ i, Continuous fun u => draw ⟨i,u⟩
  onto : Function.Surjective draw
  edge : ∀ s r, draw (point s r) = draw (point (opposite t s) (reverse r))
  no_extra : ∀ x y, draw x = draw y → Relation.EqvGen (seam t) x y

variable {t : Dart m → Dart m}

theorem Atlas.fibre (p : Atlas t S) (x y : Tiles m) :
    p.draw x = p.draw y ↔ Relation.EqvGen (seam t) x y := by
  refine ⟨p.no_extra x y,?_⟩
  intro r
  induction r with
  | rel x y h =>
    obtain ⟨s,u,rfl,rfl⟩ := h
    exact p.edge _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- The core from the crossing to the middle of a band.
The other half is read from the mate in the reverse direction. -/
def ray (d : Dart m) (leg : Bool) (r : UnitSeg) : Tiles m :=
  point (d,if leg then .innerL else .diskL,.a) r

def strand (p : Tiles m → S) (d : Dart m) :=
  {x | ∃ i r, x=p (ray d i r) ∨ x=p (ray (edgeMate d) i r)}

theorem send_core {p : Tiles m → S} {q : Tiles m → T} {e : S ≃ₜ T}
    (a : ∀ x, e (p x) = q x) (d : Dart m) :
    e '' strand p d = strand q d := by
  ext x
  constructor
  · rintro ⟨y,⟨i,r,h|h⟩,rfl⟩
    · exact ⟨i,r,.inl (by rw [h,a])⟩
    · exact ⟨i,r,.inr (by rw [h,a])⟩
  · rintro ⟨i,r,rfl|rfl⟩
    · exact ⟨_,⟨i,r,.inl rfl⟩,a _⟩
    · exact ⟨_,⟨i,r,.inr rfl⟩,a _⟩

/-- In these triangle coordinates both directions are the identity
on every triangle. This also identifies every point of every core,
with the two visits kept distinct at a crossing. -/
theorem realize [T2Space S] [T2Space T] (k : ℕ) (hk : 1≤k) (b : Branch)
    (p : Atlas (polyTurn k b) S) (q : Atlas (braidTurn k b) T) :
    ∃ e : S ≃ₜ T, (∀ i u, e (p.draw ⟨i,u⟩) = q.draw ⟨i,u⟩) ∧
      (∀ i u, e.symm (q.draw ⟨i,u⟩) = p.draw ⟨i,u⟩) ∧
      ∀ d, e '' strand p.draw d = strand q.draw d := by
  have rel (x y) : p.draw x = p.draw y ↔ q.draw x = q.draw y := by
    rw [p.fibre,q.fibre,sameSeam k hk b]
  obtain ⟨e,h⟩ := Sphere.glue (continuous_sigma_iff.mpr p.patch) p.onto
    (continuous_sigma_iff.mpr q.patch) q.onto rel
  exact ⟨e,fun _ _ => h _,fun _ _ => e.symm_apply_eq.mpr (h _).symm,send_core h⟩

end
end HardPetal.Surface
#print axioms HardPetal.Surface.realize
