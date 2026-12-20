import SphereCaps

namespace HardPetal.Sphere
open Set Fill

variable {S T I : Type*} [TopologicalSpace S] [TopologicalSpace T]
variable {C : Set S} {D : Set T}

noncomputable def replaceCaps (n : C ≃ₜ D) (b : Caps D I) (r : I → RimMap) : UnionDom C I → T :=
  Sum.elim (fun x => (n x).val) (fun z => b.atPt z.1 (disk (r z.1) z.2))

theorem hits (n : C ≃ₜ D) (b : Caps D I) (r : I → RimMap) :
    Function.Surjective (replaceCaps n b r) := by
  intro y
  rcases b.covers y with h|⟨i,p,h⟩
  · obtain ⟨x,hx⟩ := n.surjective ⟨y,h⟩
    exact ⟨.inl x,congrArg Subtype.val hx⟩
  · obtain ⟨x,hx⟩ := (disk (r i)).surjective p
    exact ⟨.inr ⟨i,x⟩,(congrArg (b.atPt i) hx).trans h⟩

def alongRim (n : C ≃ₜ D) (a : Caps C I) (b : Caps D I) (r : I → RimMap) :=
  ∀ i p (u : border p), (n ⟨a.atPt i p,(a.ends i p).mpr u⟩).val = b.atPt i (disk (r i) p)

theorem compatible {n : C ≃ₜ D} {a : Caps C I} {b : Caps D I} {r : I → RimMap}
    (h : alongRim n a b r) (x : C) (i : I) (p : Q) :
    x.val = a.atPt i p ↔ (n x).val = b.atPt i (disk (r i) p) := by
  constructor
  · intro e
    have u := (a.ends i p).mp (e ▸ x.property)
    rw [← h _ _ u,show x=⟨a.atPt i p,(a.ends i p).mpr u⟩ from Subtype.ext e]
  · intro e
    have u := (boundary_iff (r i) p).mp ((b.ends _ _).mp (e ▸ (n x).property))
    rw [← h _ _ u] at e
    exact congrArg Subtype.val (n.injective (Subtype.ext e))

theorem sameFibre {n : C ≃ₜ D} {a : Caps C I} {b : Caps D I} {r : I → RimMap}
    (h : alongRim n a b r) (x y : UnionDom C I) :
    a.union x = a.union y ↔ replaceCaps n b r x = replaceCaps n b r y := by
  rcases x with x|⟨i,p⟩ <;> rcases y with y|⟨j,q⟩
  · exact ⟨fun e => congrArg (fun z => (n z).val) (Subtype.ext e : x=y),
      fun e => congrArg Subtype.val (n.injective (Subtype.ext e))⟩
  · exact compatible h x j q
  · exact ⟨fun e => ((compatible h y i p).mp e.symm).symm,
      fun e => ((compatible h y i p).mpr e.symm).symm⟩
  · constructor
    · intro e
      obtain ⟨rfl,rfl⟩ := a.one _ _ _ _ e
      rfl
    · intro e
      obtain ⟨rfl,hp⟩ := b.one _ _ _ _ e
      obtain rfl := (disk (r i)).injective hp
      rfl

/-- The sphere map agrees everywhere with the given map on the
regular neighbourhood and is radial on each cap, in its own charts. -/
theorem extend [T2Space S] [T2Space T] [Finite I] [CompactSpace C]
    {n : C ≃ₜ D} {a : Caps C I} {b : Caps D I} {r : I → RimMap}
    (h : alongRim n a b r) :
    ∃ e : S ≃ₜ T, (∀ x : C, e x.val = (n x).val) ∧
      ∀ i p, e (a.atPt i p) = b.atPt i (disk (r i) p) := by
  have cont : Continuous (replaceCaps n b r) :=
    continuous_sum_dom.mpr ⟨continuous_subtype_val.comp n.continuous,
      continuous_sigma_iff.mpr (fun i => (b.cont i).comp (disk (r i)).continuous)⟩
  obtain ⟨e,he⟩ := glue a.continuous a.surj cont (hits n b r) (sameFibre h)
  exact ⟨e,fun x => he (.inl x),fun i p => he (.inr ⟨i,p⟩)⟩

end HardPetal.Sphere
#print axioms HardPetal.Sphere.extend
