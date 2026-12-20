import PatchCompose

/-! A geometric suspension model. The middle is an actual product.
Outside the two collars the two copies of the surface are coned
to distinct points. We do not declare an abstract quotient to be
Hausdorff. We use the subspace topology in four coordinates. -/
namespace HardPetal.Motion
open AmbientTriangle Atlas Set
noncomputable section

variable {S : Type*} [TopologicalSpace S] (c : Placement S)

def taper (z : ℝ) := min 1 (3-|z|)
def embedded (v : Level × S) : W := (v.1.val,taper v.1.val • c.pos v.2)
abbrev Shell := ↥(range (embedded c))

def surface (z : Level) (x : S) : Shell c := ⟨embedded c (z,x),mem_range_self _⟩

theorem slab {z : Level} (a : |z.val|≤2) (x : S) :
    (surface c z x).val = (z.val,c.pos x) := by
  simp only [surface,embedded,taper,min_eq_left (by linarith : 1≤3-|z.val|),one_smul]

theorem poles {z : Level} (a : |z.val|=3) (x : S) : (surface c z x).val=(z.val,0) := by
  simp [surface,embedded,taper,a]

theorem fibres (z : Level) (x y : S) :
    surface c z x=surface c z y ↔ |z.val|=3 ∨ x=y := by
  constructor
  · intro h
    by_cases a : |z.val|=3
    · exact .inl a
    have b : |z.val|<3 := lt_of_le_of_ne (abs_le.mpr z.property) a
    have nz : taper z.val ≠ 0 := (lt_min zero_lt_one (by linarith : 0<3-|z.val|)).ne'
    have e : taper z.val • c.pos x = taper z.val • c.pos y :=
      congrArg (fun w : Shell c => w.val.2) h
    right
    apply c.one
    simpa only [inv_smul_smul₀ nz] using congrArg (fun v : V => (taper z.val)⁻¹ • v) e
  · rintro (a|rfl)
    · exact Subtype.ext ((poles c a x).trans (poles c a y).symm)
    · rfl

theorem embedded_cont : Continuous (embedded c) := by
  have a : Continuous (fun v : Level × S => v.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have b : Continuous (fun v : Level × S => taper v.1.val) :=
    continuous_const.min (continuous_const.sub a.abs)
  exact a.prodMk (b.smul (c.cont.comp continuous_snd))

instance [CompactSpace S] : CompactSpace (Shell c) :=
  isCompact_iff_compactSpace.mp (isCompact_range (embedded_cont c))

abbrev Universe := Time × Shell c

def chart (v : Param × S) : Universe c := (v.1.1,surface c v.1.2 v.2)

theorem chart_cont : Continuous (chart c) := by
  have b := (embedded_cont c).comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_snd (X:=Param) (Y:=S)))
  exact (continuous_fst.comp continuous_fst).prodMk (b.subtype_mk _)

theorem chart_onto : Function.Surjective (chart c) := by
  rintro ⟨t,_,⟨⟨z,x⟩,rfl⟩⟩
  exact ⟨((t,z),x),rfl⟩

theorem chart_eq (v w : Param × S) :
    chart c v = chart c w ↔ v.1=w.1 ∧ (|v.1.2.val|=3 ∨ v.2=w.2) := by
  rcases v with ⟨⟨t,z⟩,x⟩
  rcases w with ⟨⟨u,b⟩,y⟩
  change (t,surface c z x)=(u,surface c b y) ↔ (t,z)=(u,b) ∧ (|z.val|=3 ∨ x=y)
  constructor
  · intro e
    have k : t=u := congrArg Prod.fst e
    have l : z=b := Subtype.ext (congrArg (fun v : Universe c => v.2.val.1) e)
    subst u b
    exact ⟨rfl,(fibres c _ _ _).mp (congrArg Prod.snd e)⟩
  · rintro ⟨e,a⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Prod.ext rfl ((fibres c _ _ _).mpr a)

end
end HardPetal.Motion
