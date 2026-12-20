import AnnulusSlide

namespace HardPetal.Annulus
open AmbientTriangle AmbientTriangle.Disk Fill
noncomputable section

def rect (d : Data) (p : Q) : Q :=
  ⟨(slide d (1-p.val.2) p.val.1,p.val.2),
    stays d (sub_nonneg.mpr (abs_le.mp p.property.2).2) p.property.1,p.property.2⟩

theorem continuous_rect (d : Data) : Continuous (rect d) := by
  have ha : Continuous atXY :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  exact ((((affine d).cont.comp ha).prodMk continuous_snd).comp
    continuous_subtype_val).subtype_mk _

theorem undo (d : Data) (p : Q) : rect d.inv (rect d p) = p :=
  Subtype.ext (Prod.ext (cancel d _ (sub_nonneg.mpr (abs_le.mp p.property.2).2)) rfl)

def opened (d : Data) : Q ≃ₜ Q where
  toFun := rect d
  invFun := rect d.inv
  left_inv := undo d
  right_inv := undo d.inv
  continuous_toFun := continuous_rect d
  continuous_invFun := continuous_rect d.inv

theorem fixedSides (d : Data) {p : Q} (h : |p.val.1|=1) : opened d p = p :=
  Subtype.ext (Prod.ext (fixed d (sub_nonneg.mpr (abs_le.mp p.property.2).2) h) rfl)

theorem atBottom (d : Data) {p : Q} (h : p.val.2 = -1) :
    (opened d p).val = (d.phi p.val.1,-1) := by
  change (slide d (1-p.val.2) p.val.1,p.val.2)=_
  rw [h,inner d p.property.1]

theorem atTop (d : Data) {p : Q} (h : p.val.2 = 1) : opened d p = p := by
  apply Subtype.ext
  change (slide d (1-p.val.2) p.val.1,p.val.2)=_
  rw [h,outer]
  exact Prod.ext rfl h.symm

/-- The two copies of the cut have the same transverse parameter. -/
def joint (x y : Q) :=
  x=y ∨ (|x.val.1|=1 ∧ |y.val.1|=1 ∧ x.val.2=y.val.2)

theorem respects (d : Data) {x y : Q} (h : joint x y) :
    joint (opened d x) (opened d y) := by
  rcases h with rfl|⟨a,b,c⟩
  · exact .inl rfl
  · rw [fixedSides d a,fixedSides d b]
    exact .inr ⟨a,b,c⟩

structure CutOpen (S : Type*) [TopologicalSpace S] where
  chart : Q → S
  cont : Continuous chart
  onto : Function.Surjective chart
  fibres : ∀ x y, chart x = chart y ↔ joint x y

/-- Gluing after the cut. The resulting homeomorphism agrees on
the whole outer boundary, realizes the prescribed inner map and
is the explicit piecewise affine map in the cut charts. -/
theorem matchAnnuli {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [T2Space S] [T2Space T] (p : CutOpen S) (q : CutOpen T) (d : Data) :
    ∃ e : S ≃ₜ T, (∀ x, e (p.chart x) = q.chart (opened d x)) ∧
      (∀ x, e.symm (q.chart x) = p.chart (opened d.inv x)) ∧
      (∀ x, x.val.2=1 → e (p.chart x)=q.chart x) ∧
      (∀ x, x.val.2= -1 → ∃ y : Q, y.val=(d.phi x.val.1,-1) ∧ e (p.chart x)=q.chart y) := by
  have test (x y) : p.chart x = p.chart y ↔
      (q.chart ∘ opened d) x = (q.chart ∘ opened d) y := by
    rw [p.fibres,Function.comp_apply,Function.comp_apply,q.fibres]
    refine ⟨respects d,fun h => ?_⟩
    have t := respects d.inv h
    change joint ((opened d).symm (opened d x)) ((opened d).symm (opened d y)) at t
    simpa using t
  obtain ⟨e,he⟩ := Sphere.glue p.cont p.onto (q.cont.comp (opened d).continuous)
    (q.onto.comp (opened d).surjective) test
  refine ⟨e,he,?_,?_,fun x h => ⟨_,atBottom d h,he _⟩⟩
  · intro x
    apply e.symm_apply_eq.mpr
    rw [he,Function.comp_apply]
    exact (congrArg q.chart ((opened d).apply_symm_apply x)).symm
  · intro x h
    rw [he,Function.comp_apply,atTop d h]

end
end HardPetal.Annulus
#print axioms HardPetal.Annulus.matchAnnuli
