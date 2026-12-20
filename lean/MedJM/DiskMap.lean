import DiskFill
namespace HardPetal.Fill
open AmbientTriangle AmbientTriangle.Disk Set
noncomputable section

def square : Set Point := {p | box 1 p}
abbrev Q := ↥square

instance : CompactSpace Q := by
  apply isCompact_iff_compactSpace.mp
  have e : square = Icc (-(1:ℝ)) 1 ×ˢ Icc (-(1:ℝ)) 1 := by
    ext p; simp only [square,Set.mem_ofPred,Set.mem_prod,Set.mem_Icc,box,abs_le]
  rw [e]
  exact isCompact_Icc.prod isCompact_Icc

def border (p : Q) : Prop := rim 1 p.val
theorem at_border (p : Q) : border p ↔ edge p.val :=
  ⟨fun h => ⟨p.property,h⟩,And.right⟩

/-- A PL boundary correspondence in both directions. Values off the
boundary never enter the construction. -/
structure RimMap where
  f : Point → Point
  g : Point → Point
  entry : ∀ p, edge p → edge (f p)
  out : ∀ p, edge p → edge (g p)
  gf : ∀ p, edge p → g (f p)=p
  fg : ∀ p, edge p → f (g p)=p
  finite : ∀ k, onRim f k
  back : ∀ k, onRim g k

theorem cont {f : Point → Point} (h : ∀ k, onRim f k) : Continuous (fill f) := by
  have ha : Continuous atXY :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  exact ((extension (h false)).cont.comp ha).prodMk ((extension (h true)).cont.comp ha)

def applyMap (f : Point → Point) (a : ∀ p, edge p → edge (f p)) (p : Q) : Q :=
  ⟨fill f p.val,(le_iff _ _).mp ((preserves a p.val).le.trans ((le_iff _ _).mpr p.property))⟩

def disk (h : RimMap) : Q ≃ₜ Q where
  toFun := applyMap h.f h.entry
  invFun := applyMap h.g h.out
  left_inv := fun _ => Subtype.ext (inverse h.entry h.gf _)
  right_inv := fun _ => Subtype.ext (inverse h.out h.fg _)
  continuous_toFun := ((cont h.finite).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((cont h.back).comp continuous_subtype_val).subtype_mk _

theorem along (h : RimMap) (p : Q) (hp : border p) :
    (disk h p).val = h.f p.val := at_edge _ ((at_border p).mp hp)

theorem boundary_iff (h : RimMap) (p : Q) : border (disk h p) ↔ border p := by
  rw [at_border,at_border,←unit,←unit]
  exact iff_of_eq (congrArg (· = 1) (preserves h.entry _))

theorem diskPL (h : RimMap) :
    (∀ k, onSquare (fill h.f) k ∧ onSquare (fill h.g) k) ∧
    (∀ p : Q, (disk h p).val = fill h.f p.val ∧ ((disk h).symm p).val = fill h.g p.val) :=
  ⟨fun k => ⟨restrict (extension (h.finite k)),restrict (extension (h.back k))⟩,
    fun _ => ⟨rfl,rfl⟩⟩

end
end HardPetal.Fill
#print axioms HardPetal.Fill.diskPL
