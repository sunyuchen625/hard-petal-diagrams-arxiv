import FlatExtension

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

variable {S T : Set V} {Y : Type} {C : Atlas A G} {r : Action G Y}
variable {u v : V → G} {a : Y}

structure Panel (C : Atlas A G) (S : Set V) (u : V → G) : Prop where
  inside : S⊆A
  openSet : IsOpen S
  connected : IsPreconnected S
  trivial : Triv C S u

theorem Panel.piece (h : Panel C S u) {f : V → Y}
    (e : ∀ p∈S, r (u p) (f p)=a) (i : C.Ix) {x} (b : x∈C.patch i) (s : x∈S) :
    ∀ᶠ y in 𝓝 x, r (C.frame i y) (f y)=r (C.frame i x) (f x) := by
  have z := h.trivial i x s b
  rw [h.openSet.nhdsWithin_eq s] at z
  filter_upwards [z,h.openSet.eventually_mem s] with y q p
  have g (x : V) : r (C.frame i x) (f x) =
      r ((u x*(C.frame i (id x))⁻¹)⁻¹) (r (u x) (f x)) := by
    rw [←Equiv.Perm.mul_apply,←map_mul];simp [mul_assoc]
  rw [g x,g y,q,e _ s,e _ p]

theorem solution (h : Panel C S u) (k : Panel C T v) (d : Thick A (S∪T))
    (e : ∀ p∈S∩T, r (u p*(v p)⁻¹) a=a) : Has C r := by
  classical
  let f := fun p => if p∈S then (r (u p)).symm a else (r (v p)).symm a
  have z : ∀ x∈S, r (u x) (f x)=a := by intro x b;simp [f,b]
  have t : ∀ x∈T, r (v x) (f x)=a := by
    intro x b
    by_cases q : x∈S
    · have m := e x ⟨q,b⟩
      apply (r (u x*(v x)⁻¹)).injective
      rw [m,←Equiv.Perm.mul_apply,←map_mul,inv_mul_cancel_right]
      exact z x q
    simp [f,q]
  apply extend (f:=f) d
  rintro i x ⟨b,q|q⟩
  · exact (h.piece z i b q).filter_mono nhdsWithin_le_nhds
  exact (k.piece t i b q).filter_mono nhdsWithin_le_nhds

theorem fixed_iff (h : Panel C S u) (k : Panel C T v) (d : Thick A (S∪T))
    (e : ∃ p∈S∩T, u p=v p) (r : Action G Y) :
    Has C r ↔ ∃ a, ∀ p∈S∩T, r (u p*(v p)⁻¹) a=a := by
  refine ⟨?_,fun ⟨_,g⟩ => solution h k d g⟩
  obtain ⟨x,⟨a,b⟩,t⟩ := e
  rintro ⟨f,l⟩
  refine ⟨r (v x) (f x),?_⟩
  rintro p ⟨i,j⟩
  have y := (transport_section f l h.trivial h.inside).equal h.connected i a
  have m := (transport_section f l k.trivial k.inside).equal k.connected b j
  rw [t] at y
  rw [m,←Equiv.Perm.mul_apply,←map_mul,inv_mul_cancel_right,y,m]

end
end HardPetal.Flat
