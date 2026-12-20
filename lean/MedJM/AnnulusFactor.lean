import AnnulusPanels

namespace HardPetal.Annulus
open Set Fill
variable {S : Type*} [TopologicalSpace S] [T2Space S]
variable {p q : Panel S} {d : Data} {h : S ≃ₜ S}

/-- The second panel has inner disk h(D) with the transported
coordinates and the same exterior as the first. -/
structure Nest (p q : Panel S) (d : Data) (h : S ≃ₜ S) : Prop extends Attached p q d where
  small : ∀ x, q.inner x = h (p.inner x)
  large : q.outer = p.outer

structure Split (p q : Panel S) (d : Data) (h g : S ≃ₜ S) : Prop where
  inner : ∀ x, g (p.inner x) = q.inner x
  band : ∀ x, g (p.ring x) = q.ring (opened d x)
  exterior : ∀ x, g (p.outer x) = p.outer x
  residual : ∀ x, g.symm (h (p.inner x)) = p.inner x

theorem factor (e : Nest p q d h) : ∃ g : S ≃ₜ S, Split p q d h g := by
  obtain ⟨g,hg⟩ := Sphere.glue (p.cont _) (p.onto _) (q.cont _) (q.onto _)
    e.toAttached.matching
  have a (x : Q) : g (p.inner x)=q.inner x := hg (.inl x)
  refine ⟨g,a,fun x => hg (.inr (.inl x)),?_,?_⟩
  · intro x
    exact (hg (.inr (.inr x))).trans (congrFun e.large x)
  · intro x
    apply g.symm_apply_eq.mpr
    rw [a,e.small]

omit [T2Space S] in
theorem support {g : S ≃ₜ S} (e : Split p q d h g) :
    (∀ x ∈ range p.outer, g x = x) ∧
    (∀ x ∈ range p.inner, (h.trans g.symm) x = x) ∧
    (∀ x, g ((h.trans g.symm) x) = h x) := by
  refine ⟨?_,?_,fun x => g.apply_symm_apply _⟩
  · rintro _ ⟨p,rfl⟩
    exact e.exterior p
  · rintro _ ⟨p,rfl⟩
    exact e.residual p

end HardPetal.Annulus
#print axioms HardPetal.Annulus.factor
