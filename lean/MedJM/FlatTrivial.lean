import FlatPropagate

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

open scoped unitInterval
variable {C : Atlas A G} {S T : Set V} {u v : V → G}

abbrev Triv (C : Atlas A G) (S : Set V) (u : V → G) := Frame C id S u

theorem Triv.restrict (h : Triv C S u) (s : T⊆S) : Triv C T u := h.mono s

theorem constant {p : V} {S : Set V} (C : Atlas A G) :
    Frame C (fun _ : V => p) S (fun _ => (1:G)) :=
  fun _ _ _ _ => Eventually.of_forall fun _ => rfl

theorem convex_frame (C : Atlas A G) (s : S⊆A) (e : S.Nonempty) (b : Convex ℝ S) :
    ∃ u, Triv C S u := by
  obtain ⟨p,k⟩ := e
  let H : I × V → V := fun z => (1-z.1.val) • p + z.1.val • z.2
  have h : Continuous H := by unfold H;fun_prop
  have d : ∀ t x, x∈S → H (t,x)∈A := fun t _ a =>
    s (b k a (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  have z : Frame C (fun x => H (0,x)) S (fun _ => (1:G)) := by
    simpa [H] using (constant (p:=p) (S:=S) C)
  obtain ⟨u,g⟩ := transport h d z
  refine ⟨u,?_⟩
  rw [show (fun x => H (1,x))=id by funext x;simp [H]] at g
  exact g

theorem Triv.shift (h : Triv C S u) (a : G) : Triv C S (fun x => a*u x) := by
  intro i x p k
  filter_upwards [h i x p k] with y t
  simp only [mul_assoc,t]

theorem Triv.compare (h : Triv C S u) (k : Triv C S v) (s : S⊆A) :
    Local S (fun x => u x*(v x)⁻¹) := by
  intro x a
  obtain ⟨i,b⟩ := C.cover _ (s a)
  filter_upwards [h i x a b,k i x a b] with y g z
  have r (x) : u x*(v x)⁻¹=u x*(C.frame i (id x))⁻¹ * (v x*(C.frame i (id x))⁻¹)⁻¹ := by
    simp [mul_assoc]
  rw [r x,r y,g,z]

theorem Triv.overlap (h : Triv C S u) (k : Triv C T v) (s : S⊆A) :
    Local (S ∩ T) (fun x => u x*(v x)⁻¹) :=
  Triv.compare (C:=C) (h.mono inter_subset_left) (k.mono inter_subset_right)
    (inter_subset_left.trans s)

end
end HardPetal.Flat
