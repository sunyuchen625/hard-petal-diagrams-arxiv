import PetalExcess

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

/-- An atlas of flat, possibly nonabelian, transports. The frames
themselves need not be continuous. On any overlap, their change
of coordinates is locally constant. No action of a knot group
or presentation theorem is assumed. -/
structure Atlas (A : Set V) (G : Type) [Group G] where
  Ix : Type
  patch : Ix → Set V
  frame : Ix → V → G
  inside : ∀ i, patch i ⊆ A
  isOpen : ∀ i, IsOpen (patch i)
  cover : ∀ x∈A, ∃ i, x∈patch i
  constant : ∀ i j x, x∈patch i → x∈patch j →
    ∀ᶠ y in 𝓝 x, frame i y * (frame j y)⁻¹ = frame i x * (frame j x)⁻¹

variable {X Y : Type*} [TopologicalSpace X] {S T : Set X} {f : X → Y}

def Local (S : Set X) (f : X → Y) :=
  ∀ x∈S, ∀ᶠ y in 𝓝[S] x, f y=f x

theorem Local.equal (h : Local S f) (p : IsPreconnected S) {x y} (a : x∈S) (b : y∈S) :
    f x=f y := by
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  apply p.constant _ a b
  intro z u
  exact (tendsto_const_nhds (x:=f z)).congr' (EventuallyEq.symm (h z u))

variable {C : Atlas A G} {γ : X → V} {w : X → G}

def Frame (C : Atlas A G) (γ : X → V) (S : Set X) (w : X → G) :=
  ∀ i x, x∈S → γ x∈C.patch i → ∀ᶠ y in 𝓝[S] x,
    w y*(C.frame i (γ y))⁻¹=w x*(C.frame i (γ x))⁻¹

theorem Frame.mono (t : Frame C γ S w) (h : T⊆S) : Frame C γ T w :=
  fun i x a b => (t i x (h a) b).filter_mono (nhdsWithin_mono _ h)

theorem Frame.change {v : X → G} (t : Frame C γ S w) (h : EqOn w v S) :
    Frame C γ S v := by
  intro i x a b
  filter_upwards [t i x a b,self_mem_nhdsWithin] with y k m
  rw [←h m,←h a];exact k

theorem Frame.trivial (c : Continuous γ) (i : C.Ix) (h : MapsTo γ S (C.patch i)) (g : G) :
    Frame C γ S (fun x => g * C.frame i (γ x)) := by
  intro j x a b
  filter_upwards [(c.continuousWithinAt (x:=x) (s:=S)).tendsto.eventually
    (C.constant i j _ (h a) b)] with y m
  simp only [mul_assoc,m]

theorem Frame.same (u : Frame C γ S w) (p : IsPreconnected S)
    (i : C.Ix) (g : MapsTo γ S (C.patch i)) {x y} (a : x∈S) (b : y∈S) :
    w x*(C.frame i (γ x))⁻¹=w y*(C.frame i (γ y))⁻¹ :=
  Local.equal (f:=fun z => w z*(C.frame i (γ z))⁻¹) (fun z h => u _ z h (g h)) p a b

end
end HardPetal.Flat
