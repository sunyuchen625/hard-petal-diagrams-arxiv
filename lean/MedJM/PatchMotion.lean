import AtlasDisk

/-! The two-parameter disk motion. We use real values for the
formulas and compact intervals for the pasted space-time track. -/
namespace HardPetal.Motion
open AmbientTriangle AmbientTriangle.Disk Fill Atlas Set
noncomputable section

abbrev Time := ↥(Icc (0:ℝ) 1)
abbrev Level := ↥(Icc (-(3:ℝ)) 3)
abbrev Param := Time × Level

def put (t z : ℝ) (p : Q) : W := (t,p.val.1,p.val.2,z)

theorem bound {f g : Point → Point} (h : Half f g) (t z : ℝ) (p : Q) :
    box 1 (cone f (rho t z) p.val) := by
  rw [cone]
  split
  · next m =>
    have a := stretch_box m.1.le (h.maps _ (unscale_box m.1 m.2))
    have k : rho t z≤1 := min_le_left _ _
    exact ⟨a.1.trans k,a.2.trans k⟩
  · exact p.property

def diskAt {f g : Point → Point} (h : Half f g) (t z : ℝ) (p : Q) : Q :=
  ⟨cone f (rho t z) p.val,bound h t z p⟩

theorem put_eq {f g : Point → Point} (h : Half f g) (t z : ℝ) (p : Q) :
    extend rho f (put t z p) = put t z (diskAt h t z p) := rfl

theorem diskCont {f g : Point → Point} (h : Half f g) :
    Continuous (fun v : Param × Q => diskAt h v.1.1.val v.1.2.val v.2) := by
  have a : Continuous (fun v : Param × Q => put v.1.1.val v.1.2.val v.2) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have b := (extend_poly h rhoPL rho0).cont.comp a
  exact ((continuous_fst.comp (continuous_snd.comp b)).prodMk
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp b)))).subtype_mk _

theorem still {f g : Point → Point} (h : Half f g) (t z : ℝ) {p : Q} (m : border p) :
    diskAt h t z p = p := by
  apply Subtype.ext
  exact congrArg xy (fixes_side h (put t z p) (m.imp Eq.ge Eq.ge))

variable {S : Type*} [TopologicalSpace S]
variable {c : Placement S} {u : Patch c} {h : S ≃ₜ S}

open Classical in
def step (f : Fixed u h) (r : Regular c h) (t z : ℝ) (x : S) : S :=
  if e : x ∈ range u.loc then u.loc (diskAt (half f r) t z e.choose) else x

theorem inDisk (f : Fixed u h) (r : Regular c h) (t z : ℝ) (p : Q) :
    step f r t z (u.loc p) = u.loc (diskAt (half f r) t z p) := by
  have m : u.loc p∈range u.loc := mem_range_self _
  rw [step,dite_eq_left m,u.embed m.choose_spec]

theorem inRest (f : Fixed u h) (r : Regular c h) (t z : ℝ) (p : Q) :
    step f r t z (u.rest p) = u.rest p := by
  by_cases e : u.rest p ∈ range u.loc
  · obtain ⟨y,k⟩ := e
    have m := (u.meet y).mp ⟨p,k.symm⟩
    rw [←k,inDisk,still _ _ _ m]
  rw [step,dite_eq_right e]

end
end HardPetal.Motion
