import DiskMap

/-! From single-curve disk charts to all the complementary caps.
The charts on either side are precisely the input from Schoenflies. -/
namespace HardPetal.Sphere
open Set Fill
variable {S I : Type*} [TopologicalSpace S]

structure Chart (a : Cut S) (s : Bool) where
  atPt : Q → S
  cont : Continuous atPt
  one : Function.Injective atPt
  covers : range atPt = closure (a.side s)
  ends : ∀ p, atPt p ∈ a.rim ↔ border p

structure Caps (C : Set S) (I : Type*) where
  atPt : I → Q → S
  cont : ∀ i, Continuous (atPt i)
  one : ∀ i p j q, atPt i p = atPt j q → i=j ∧ p=q
  covers : ∀ x, x ∈ C ∨ ∃ i p, atPt i p=x
  ends : ∀ i p, atPt i p ∈ C ↔ border p

variable {U C : Set S} {c : I → Cut S}

/-- No choice of the away sides and no hypothesis on the number
or shape of the complementary components is required. -/
theorem assemble [PreconnectedSpace S] [Finite I] (g : Boundary U c)
    (charts : ∀ i s, Nonempty (Chart (c i) s)) :
    ∃ a : Caps (closure U) I, ∀ i p, a.atPt i p ∈ (c i).rim ↔ border p := by
  obtain ⟨b,cover,meet,dis⟩ := complement g
  let d (i : I) := Classical.choice (charts i (!(b i)))
  have r (i : I) : range (d i).atPt = closure (outside c b i) := (d i).covers
  have m (i : I) (p : Q) : (d i).atPt p ∈ closure (outside c b i) := by
    rw [← r]; exact mem_range_self p
  refine ⟨⟨fun i => (d i).atPt,fun i => (d i).cont,?_,?_,?_⟩,fun i => (d i).ends⟩
  · intro i p j q e
    by_cases h : i=j
    · subst j; exact ⟨rfl,(d i).one e⟩
    exact (Set.disjoint_left.mp (dis i j h) (m i p) (e.symm ▸ m j q)).elim
  · intro x
    by_cases h : x∈closure U
    · exact .inl h
    have e : x∈⋃ i, outside c b i := cover ▸ (show x∈(closure U)ᶜ from h)
    obtain ⟨i,p⟩ := mem_iUnion.mp e
    right
    refine ⟨i,?_⟩
    change x ∈ range (d i).atPt
    rw [r]
    exact subset_closure p
  · intro i p
    rw [←(d i).ends,←meet]
    exact ⟨fun h => ⟨m i p,h⟩,And.right⟩

abbrev UnionDom (C : Set S) (I : Type*) := ↥C ⊕ (Σ _ : I, Q)

def Caps.union (a : Caps C I) : UnionDom C I → S :=
  Sum.elim Subtype.val (fun z => a.atPt z.1 z.2)

theorem Caps.continuous (a : Caps C I) : Continuous a.union :=
  continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_sigma_iff.mpr a.cont⟩

theorem Caps.surj (a : Caps C I) : Function.Surjective a.union := by
  intro x
  rcases a.covers x with h|⟨i,p,h⟩
  · exact ⟨.inl ⟨x,h⟩,rfl⟩
  · exact ⟨.inr ⟨i,p⟩,h⟩

end HardPetal.Sphere
#print axioms HardPetal.Sphere.assemble
