import SphereComplement

/-! Descent with the prescribed parametrization on *every* piece.
We use it on coloured triangulations, on the cut annulus, and on
closed disk patches. No continuity of selected representatives is needed. -/
namespace HardPetal.Sphere
open Topology

variable {A S T : Type*} [TopologicalSpace A] [TopologicalSpace S] [TopologicalSpace T]
variable {p : A → S} {q : A → T}

theorem descend (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (same : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : S ≃ₜ T, ∀ x, e (p x) = q x := by
  obtain ⟨r,hr⟩ := hp.surjective.hasRightInverse
  obtain ⟨s,hs⟩ := hq.surjective.hasRightInverse
  have a (x : A) : q (r (p x)) = q x := (same _ _).mp (hr _)
  have b (x : A) : p (s (q x)) = p x := (same _ _).mpr (hs _)
  have c : Continuous (q ∘ r) := hp.continuous_iff.mpr ((funext a : (q ∘ r) ∘ p=q).symm ▸
    hq.continuous)
  have d : Continuous (p ∘ s) := hq.continuous_iff.mpr ((funext b : (p ∘ s) ∘ q=p).symm ▸
    hp.continuous)
  refine ⟨⟨⟨q ∘ r,p ∘ s,?_,?_⟩,c,d⟩,a⟩
  · intro x
    exact (b _).trans (hr x)
  · intro y
    exact (a _).trans (hs y)

theorem glue [CompactSpace A] [T2Space S] [T2Space T]
    (cp : Continuous p) (sp : Function.Surjective p)
    (cq : Continuous q) (sq : Function.Surjective q)
    (same : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : S ≃ₜ T, ∀ x, e (p x) = q x :=
  descend (cp.isClosedMap.isQuotientMap cp sp) (cq.isClosedMap.isQuotientMap cq sq) same

end HardPetal.Sphere
#print axioms HardPetal.Sphere.glue
