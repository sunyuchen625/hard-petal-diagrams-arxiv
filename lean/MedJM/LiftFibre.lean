import LiftSeparate
import Compose
import Polyhedral

namespace HardPetal.Vertical
noncomputable section
open AmbientTriangle

abbrev Scalar := ℝ → ℝ → ℝ → ℝ → ℝ
def run (φ : Scalar) (u : W) : W := (u.1,u.2.1,u.2.2.1,φ u.1 u.2.1 u.2.2.1 u.2.2.2)

/-- Both adjunctions are useful: an inverse exchanges min and max. -/
structure Fibre where
  up : Scalar
  dn : Scalar
  fp : PL (fun u => up u.1 u.2.1 u.2.2.1 u.2.2.2)
  bp : PL (fun u => dn u.1 u.2.1 u.2.2.1 u.2.2.2)
  fwd : ∀ t x y z w, up t x y z ≤ w ↔ z ≤ dn t x y w
  bwd : ∀ t x y z w, w ≤ up t x y z ↔ dn t x y w ≤ z

namespace Fibre
def line (s : ℝ) (h : 0<s) (g : ℝ → ℝ → ℝ → ℝ)
    (hg : PL (fun u => g u.1 u.2.1 u.2.2.1)) : Fibre where
  up t x y z := s*z+g t x y
  dn t x y w := s⁻¹*(w-g t x y)
  fp := (PL.z.scale s).add hg
  bp := (PL.z.sub hg).scale _
  fwd _ _ _ _ _ := by rw [←le_sub_iff_add_le,scale_le h]
  bwd _ _ _ _ _ := by rw [←sub_le_iff_le_add,le_scale h]

def ident : Fibre := ⟨fun _ _ _ z => z, fun _ _ _ z => z,PL.z,PL.z,
  fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩

def lower (a b : Fibre) : Fibre where
  up t x y z := min (a.up t x y z) (b.up t x y z)
  dn t x y z := max (a.dn t x y z) (b.dn t x y z)
  fp := a.fp.lo b.fp
  bp := a.bp.hi b.bp
  fwd _ _ _ _ _ := by rw [min_le_iff,le_max_iff,a.fwd,b.fwd]
  bwd _ _ _ _ _ := by rw [le_min_iff,max_le_iff,a.bwd,b.bwd]

def upper (a b : Fibre) : Fibre where
  up t x y z := max (a.up t x y z) (b.up t x y z)
  dn t x y z := min (a.dn t x y z) (b.dn t x y z)
  fp := a.fp.hi b.fp
  bp := a.bp.lo b.bp
  fwd _ _ _ _ _ := by rw [max_le_iff,le_min_iff,a.fwd,b.fwd]
  bwd _ _ _ _ _ := by rw [le_max_iff,min_le_iff,a.bwd,b.bwd]

def value (a : Fibre) (p : Mark) := a.up 1 p.x p.y p.z

def homeo (a : Fibre) : W ≃ₜ W where
  toFun := run a.up
  invFun := run a.dn
  left_inv := by
    rintro ⟨t,x,y,z⟩
    have eq : a.dn t x y (a.up t x y z)=z :=
      le_antisymm ((a.bwd ..).mp le_rfl) ((a.fwd ..).mp le_rfl)
    simp only [run,eq]
  right_inv := by
    rintro ⟨t,x,y,z⟩
    have eq : a.up t x y (a.dn t x y z)=z :=
      le_antisymm ((a.fwd ..).mpr le_rfl) ((a.bwd ..).mpr le_rfl)
    simp only [run,eq]
  continuous_toFun := PL.time.cont.prodMk (PL.x.cont.prodMk (PL.y.cont.prodMk a.fp.cont))
  continuous_invFun := PL.time.cont.prodMk (PL.x.cont.prodMk (PL.y.cont.prodMk a.bp.cont))

theorem forward (a : Fibre) : PLMap a.homeo := ⟨.time,.x,.y,a.fp⟩
theorem backward (a : Fibre) : PLMap a.homeo.symm := ⟨.time,.x,.y,a.bp⟩

def ofPlane (p : Plane) := line p.c p.steep (fun _ x y => p.a*x+p.b*y+p.d)
  (((PL.x.scale _).add (PL.y.scale _)).add (.c _))

theorem ofPlane_val (p : Plane) (q : Mark) : (ofPlane p).value q=p.val q := by
  change p.c*q.z + (p.a*q.x+p.b*q.y+p.d) = _
  rw [Plane.val]; ring

end Fibre

end
end HardPetal.Vertical
