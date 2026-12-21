import PetalAbsolute

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

def accepts (D : Test G) (A : Set V) := ∃ C : Atlas A G, D (fun _ r => Has C r)
variable {Y : Type} {f g : V → V} {C : Atlas A G}

structure Charts (f g : V → V) (B A : Set V) : Prop where
  src : IsOpen B
  dst : IsOpen A
  forward : ContinuousOn f B
  backward : ContinuousOn g A
  toTarget : MapsTo f B A
  toSource : MapsTo g A B
  left : LeftInvOn g f B
  right : LeftInvOn f g A

theorem Charts.rev (h : Charts f g B A) : Charts g f A B :=
  ⟨h.dst,h.src,h.backward,h.forward,h.toSource,h.toTarget,h.right,h.left⟩

def pullback (h : Charts f g B A) (C : Atlas A G) : Atlas B G where
  Ix := C.Ix
  patch i := B ∩ f ⁻¹' C.patch i
  frame i := C.frame i ∘ f
  inside _ := inter_subset_left
  isOpen i := h.forward.isOpen_inter_preimage h.src (C.isOpen i)
  cover x k := by
    obtain ⟨i,j⟩ := C.cover _ (h.toTarget k)
    exact ⟨i,k,j⟩
  constant i j x k l := (h.forward.continuousAt (h.src.mem_nhds k.1)).eventually
    (C.constant i j _ k.2 l.2)

theorem pull_iff (h : Charts f g B A) (C : Atlas A G) (m : Action G Y) :
    Has (pullback h C) m ↔ Has C m := by
  constructor
  · rintro ⟨u,a⟩
    refine ⟨u ∘ g,?_⟩
    intro i x k
    have t : MapsTo g (C.patch i) ((pullback h C).patch i) := by
      intro y z
      exact ⟨h.toSource (C.inside _ z),show f (g y)∈C.patch i by rw [h.right (C.inside _ z)];exact z⟩
    have b := h.backward.mono (C.inside i)
    filter_upwards [((b x k).tendsto_nhdsWithin t).eventually (a i _ (t k)),self_mem_nhdsWithin]
      with y e w
    simpa [pullback,h.right (C.inside i k),h.right (C.inside i w)] using e
  rintro ⟨u,a⟩
  refine ⟨u ∘ f,?_⟩
  intro i x k
  have b := h.forward.mono ((pullback h C).inside i)
  have t : MapsTo f ((pullback h C).patch i) (C.patch i) := fun _ j => j.2
  exact ((b x k).tendsto_nhdsWithin t).eventually (a i _ (t k))

theorem carry (D : Test G) (h : Charts f g B A) (x : accepts D A) : accepts D B := by
  obtain ⟨C,t⟩ := x
  refine ⟨pullback h C,?_⟩
  have k : (fun Y (m : Action G Y) => Has (pullback h C) m)=(fun _ m => Has C m) :=
    funext fun _ => funext fun m => propext (pull_iff ..)
  rw [k];exact t

def remove (A : Set V) (p : V) := A ∩ {p}ᶜ

theorem thick (p : V) (o : IsOpen A) : Thick A (remove A p) := by
  apply thick_axis o (o.inter isClosed_singleton.isOpen_compl) p.1 p.2.2
  rintro q ⟨a,b⟩
  refine ⟨a,?_⟩
  rintro (rfl : q=p)
  exact b.elim (fun h => h rfl) (fun h => h rfl)

def cut (C : Atlas A G) (p : V) : Atlas (remove A p) G where
  Ix := C.Ix
  patch i := C.patch i ∩ {p}ᶜ
  frame := C.frame
  inside i := inter_subset_inter (C.inside i) Subset.rfl
  isOpen i := (C.isOpen i).inter isClosed_singleton.isOpen_compl
  cover x a := by
    obtain ⟨i,h⟩ := C.cover _ a.1
    exact ⟨i,h,a.2⟩
  constant i j x a b := C.constant i j x a.1 b.1

theorem cut_iff (o : IsOpen A) (p : V) (C : Atlas A G) (m : Action G Y) :
    Has (cut C p) m ↔ Has C m := by
  constructor
  · rintro ⟨u,h⟩
    apply extend (f:=u) (thick p o)
    intro i x a
    have k : C.patch i ∩ remove A p ⊆ (cut C p).patch i := fun _ b => ⟨b.1,b.2.2⟩
    exact (h i x (k a)).filter_mono (nhdsWithin_mono _ k)
  rintro ⟨u,h⟩
  exact ⟨u,fun i x a => (h i x a.1).filter_mono (nhdsWithin_mono _ inter_subset_left)⟩

theorem restrict (o : IsOpen A) (D : Test G) (p : V) (x : accepts D A) :
    accepts D (remove A p) := by
  obtain ⟨C,t⟩ := x
  refine ⟨cut C p,?_⟩
  have k : (fun Y (m : Action G Y) => Has (cut C p) m)=(fun _ m => Has C m) :=
    funext fun _ => funext fun m => propext (cut_iff o p C m)
  rw [k];exact t

end
end HardPetal.Space
