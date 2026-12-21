import AngularGerms

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

theorem Legal.tagged (f : Legal w n) (a : ℕ → G) (g : 0<b) (l : b<N n) (s : p∈band n b)
    (x : p∈Flat.up (curve w)) (y : p∈Flat.down (curve w)) :
    tag n a p=paint n a (bearing n p) := by
  have e (i : ℕ) (m : i<L n) (c : proj n p∈beam n i) : False :=
    (f.height m s c).2.mp y ((f.height m s c).1.mp x)
  have z := bounded n p
  rcases pieces f.depth z (f.right g l s (.inl x)) (belongs n p) with t|t|t
  · generalize bearing n p=i at *
    obtain ⟨j,h,rfl|rfl⟩ := parity z
    · rw [colored];exact one f.depth (inside n j) (inner_near f.depth h t s.1)
    rw [clear];exact zero f.depth (empty f.depth h t)
  · exact (e _ z t).elim
  exact (e _ (follows z) t).elim

def highFrame (G : Type) [Group G] (_ : V) : G := 1
def lowFrame (n : ℕ) (a : ℕ → G) (p : V) := (tag n a p)⁻¹
open Classical in
def splice (n : ℕ) (w : Word) (a U D : ℕ → G) (p : V) :=
  if p∈Flat.up (curve w) then U (bearing n p) else D (bearing n p) * lowFrame n a p

def Good (u v : V → G) (p : V) :=
  ∀ᶠ q in 𝓝 p, u q*(v q)⁻¹=u p*(v p)⁻¹

theorem Good.flip (g : Good u v p) : Good v u p := by
  filter_upwards [g] with q e
  simpa using congrArg Inv.inv e

variable {U D : ℕ → G}

theorem Scheme.low (s : Scheme n w a b U D) (f : Legal w n) (g : 0<b) (l : b<N n)
    (m : p∈band n b) (d : p∈Flat.down (curve w)) :
    splice n w a U D p * (lowFrame n a p)⁻¹=D (bearing n p) := by
  unfold splice
  split
  · rename_i x
    rw [lowFrame,inv_inv,f.tagged a g l m x d,←s.cell _ (bounded n p),mul_inv_cancel_left]
  rw [mul_inv_cancel_right]

theorem Scheme.high_ok (s : Scheme n w a b U D) (f : Legal w n) (g : 0<b) (l : b<N n)
    (m : p∈band n b) (d : p∈Flat.up (curve w)) :
    Good (splice n w a U D) (highFrame G) p := by
  have t := glued f.depth (f.right g l m (.inl d)) (U:=U)
    (fun i k e => s.up i k ((f.height k m e).1.mp d))
  filter_upwards [t,(sky_open (Board.compact_poly (poly_curve w)) _).eventually_mem d] with q h x
  rw [splice,splice,ite_eq_left x,ite_eq_left d,h]
  rfl

theorem Scheme.low_ok (s : Scheme n w a b U D) (f : Legal w n) (g : 0<b) (l : b<N n)
    (m : p∈band n b) (d : p∈Flat.down (curve w)) :
    Good (splice n w a U D) (lowFrame n a) p := by
  have t := glued f.depth (f.right g l m (.inr d)) (U:=D)
    (fun i k e => s.down i k ((f.height k m e).2.mp d))
  filter_upwards [t,(sky_open (Board.compact_poly (poly_curve w)) _).eventually_mem d,
    (band_open n b).eventually_mem m] with q h x y
  rw [s.low f g l y x,s.low f g l m d,h]

end
end HardPetal.Angular
