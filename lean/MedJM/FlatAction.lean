import FlatTrivial

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

variable {Y : Type} {C : Atlas A G} {S : Set V}
abbrev Action (G Y : Type) [Group G] := G →* Equiv.Perm Y

def Has (C : Atlas A G) (r : Action G Y) :=
  ∃ f : V → Y, ∀ i, Local (C.patch i) (fun x => r (C.frame i x) (f x))

theorem transport_section {r : Action G Y} (f : V → Y)
    (e : ∀ i, Local (C.patch i) (fun x => r (C.frame i x) (f x)))
    {u : V → G} (h : Triv C S u) (s : S⊆A) : Local S (fun x => r (u x) (f x)) := by
  intro x a
  obtain ⟨i,b⟩ := C.cover _ (s a)
  have z := e i x b
  rw [(C.isOpen i).nhdsWithin_eq b] at z
  filter_upwards [h i x a b,z.filter_mono nhdsWithin_le_nhds] with y q p
  have g (x) : r (u x) (f x) =
      r (u x*(C.frame i (id x))⁻¹) (r (C.frame i x) (f x)) := by
    rw [←Equiv.Perm.mul_apply,←map_mul]
    simp
  rw [g x,g y,q,p]

def pull (C : Atlas A G) (m : V ≃ₜ V) (s : ∀ x, x∈B ↔ m x∈A) : Atlas B G where
  Ix := C.Ix
  patch i := m ⁻¹' C.patch i
  frame i := C.frame i ∘ m
  inside i x h := (s x).mpr (C.inside i h)
  isOpen i := (C.isOpen i).preimage m.continuous
  cover x h := C.cover _ ((s x).mp h)
  constant i j x a b := m.continuous.continuousAt.eventually (C.constant i j (m x) a b)

theorem pull_iff (C : Atlas A G) (m : V ≃ₜ V) (s : ∀ x, x∈B ↔ m x∈A)
    (r : Action G Y) : Has (pull C m s) r ↔ Has C r := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f ∘ m.symm,?_⟩
    intro i x a
    have v : MapsTo m.symm (C.patch i) (m ⁻¹' C.patch i) := by
      intro y b;simpa using b
    have k := h i (m.symm x) (v a)
    have g := (m.symm.continuous.continuousWithinAt (x:=x)).tendsto_nhdsWithin v
    simpa [pull] using g.eventually k
  rintro ⟨f,h⟩
  exact ⟨f ∘ m,fun i x a => (m.continuous.continuousWithinAt.tendsto_nhdsWithin
    (show MapsTo m (m ⁻¹' C.patch i) (C.patch i) from mapsTo_preimage ..)).eventually (h i _ a)⟩

/-- The predicate on all actions is evaluated on a single flat system. -/
def Test (G : Type) [Group G] :=
  ((Y : Type) → Action G Y → Prop) → Prop

def passes (D : Test G) (K : Set V) :=
  ∃ C : Atlas Kᶜ G, D (fun _ r => Has C r)

theorem back (D : Test G) (m : V ≃ₜ V) (e : m '' B=A) (t : passes D A) : passes D B := by
  have s (x) : x∈Bᶜ ↔ m x∈Aᶜ := by rw [←e];simp
  obtain ⟨C,u⟩ := t
  refine ⟨pull C m s,?_⟩
  have k : (fun Y (r : Action G Y) => Has (pull C m s) r)=(fun _ r => Has C r) :=
    funext fun _ => funext fun _ => propext (pull_iff ..)
  rw [k];exact u

theorem ambient (D : Test G) (e : Warp.Iso A B) : passes D A ↔ passes D B := by
  obtain ⟨_,_,⟨w⟩⟩ := e
  let m := slice w.H w.level 1
  have b : m '' A=B := w.finish
  exact ⟨back D m.symm (by rw [←b,image_image];simp),back D m b⟩

end
end HardPetal.Flat
