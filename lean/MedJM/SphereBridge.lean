import JointAmbient

/-! The sphere step of S3. All inputs describe the two pictures,
the square charts and their changes of coordinates. None is a
sphere homeomorphism, an isotopy, or an identification of knot types. -/
namespace HardPetal.Bridge
open AmbientTriangle Annulus Atlas Surface Motion Joint ReturnGrid
noncomputable section

variable {S : Type*} [TopologicalSpace S] {c : Placement S}
variable {k : ℕ} {b : Branch}

/-- Two nested polygonal disk configurations and their cut charts.
The supports are E and the complement of the interior of D. -/
structure Disks (c : Placement S) where
  p : Panel S
  q : Panel S
  d : Data
  attached : Attached p q d
  pPL : PanelPL c p
  qPL : PanelPL c q
  common : q.outer=p.outer
  big : Patch c
  smallComplement : Patch c
  offBig : big.rest=p.outer
  inSmall : smallComplement.rest=p.inner

/-- Pointwise placement of the small disk in corresponding faces.
The same parameters are used before and after the triangle matching. -/
structure Inputs (c : Placement S) (k : ℕ) (b : Branch) where
  u : Surface.Atlas (polyTurn k b) S
  v : Surface.Atlas (braidTurn k b) S
  left : Triangulated c u
  right : Triangulated c v
  charts : Disks c
  place : Fill.Q → Tiles (2*k+1)
  src : ∀ x, u.draw (place x) = charts.p.inner x
  dst : ∀ x, v.draw (place x) = charts.q.inner x

theorem isotopy [T2Space S] (i : Disks c) (h : S ≃ₜ S) (a : Regular c h)
    (z : ∀ x, i.q.inner x=h (i.p.inner x)) :
    ∃ m : Track h, Jointly c m := by
  have n : Nest i.p i.q i.d h := ⟨i.attached,z,i.common⟩
  obtain ⟨g,f⟩ := factor n
  have gr := splitPL i.pPL i.qPL f
  have b : Fixed i.big g := by
    intro x
    rw [i.offBig,f.exterior]
  have l : Fixed i.smallComplement (h.trans g.symm) := by
    intro x
    rw [i.inSmall]
    exact f.residual x
  have e : (h.trans g.symm).trans g=h := by
    ext1 x
    exact g.apply_symm_apply _
  have a₁ := Joint.disk l (a.thenDo gr.symm)
    (by rw [i.inSmall]; exact i.pPL.inner)
  have a₂ := Joint.disk b gr (by rw [i.offBig]; exact i.pPL.outer)
  have w : ∃ m : Track ((h.trans g.symm).trans g), Jointly c m := ⟨_,a₁.thenDo a₂⟩
  rwa [e] at w

/-- A time- and level-preserving ambient isotopy of the geometric
suspension. The formulas hold for every point of each triangle,
including the identified edges. Both directions have finite affine
descriptions in the ambient space-time coordinates. -/
theorem signed [T2Space S] (i : Inputs c k b) (hk : 1≤k) :
    ∃ H : Universe c ≃ₜ Universe c, AmbientPL H ∧ AmbientPL H.symm ∧
      (∀ x, H (zeroT,x)=(zeroT,x)) ∧
      (∀ t z, 2 ≤ |z.val| → ∀ x, H (t,surface c z x)=(t,surface c z x)) ∧
      (∀ z, |z.val|≤1 → ∀ x, H (oneT,surface c z (i.u.draw x)) =
        (oneT,surface c z (i.v.draw x))) ∧
      (∀ t z x, ∃ y, H (t,surface c z x)=(t,surface c z y)) := by
  have cont : Continuous i.u.draw := continuous_sigma_iff.mpr i.u.patch
  let _ : CompactSpace S := i.u.onto.compactSpace cont
  obtain ⟨h,r,w,_⟩ := realizePL k hk b i.u i.v i.left i.right
  have eq (x) : h (i.u.draw x)=i.v.draw x := w x.1 x.2
  obtain ⟨m,j⟩ := isotopy i.charts h r (by
    intro x
    rw [←i.src,←i.dst,eq])
  obtain ⟨A⟩ := total c m
  obtain ⟨u,v⟩ := onShell j A
  refine ⟨A.move,u,v,A.start,A.fixed,?_,fun t z x => ⟨_,A.formula _ _ _⟩⟩
  intro z hz x
  rw [A.finish z hz,eq]

end
end HardPetal.Bridge
#print axioms HardPetal.Bridge.isotopy
#print axioms HardPetal.Bridge.signed
