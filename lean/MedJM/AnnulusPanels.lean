import AnnulusMatch

/-! Two disks with an intervening cut annulus. The gluing constraints
are stated on the individual charts. The exterior disk is carried
with its original parametrization. -/
namespace HardPetal.Annulus
open Set Fill
noncomputable section

abbrev J := ↥(Icc (-(1:ℝ)) 1)
def first (p : Q) : J := ⟨p.val.1,abs_le.mp p.property.1⟩

def bound (d : Data) (u : J) : J :=
  ⟨d.phi u.val,d.low.symm.le.trans (d.phi.monotone u.property.1),
    (d.phi.monotone u.property.2).trans d.high.le⟩

theorem boundary (d : Data) {p : Q} (h : p.val.2= -1) :
    first (opened d p) = bound d (first p) := Subtype.ext (congrArg Prod.fst (atBottom d h))

structure Panel (S : Type*) [TopologicalSpace S] where
  inner : Q → S
  ring : Q → S
  outer : Q → S
  low : J → Q
  high : J → Q
  cin : Continuous inner
  cmid : Continuous ring
  cout : Continuous outer
  iin : Function.Injective inner
  iout : Function.Injective outer
  apart : ∀ x y, inner x ≠ outer y
  cut : ∀ x y, ring x = ring y ↔ joint x y
  start : ∀ x p, inner x=ring p ↔ p.val.2= -1 ∧ x=low (first p)
  finish : ∀ x p, outer x=ring p ↔ p.val.2=1 ∧ x=high (first p)
  cover : ∀ x, x ∈ range inner ∨ x ∈ range ring ∨ x ∈ range outer

variable {S : Type*} [TopologicalSpace S]

def Panel.paste (p : Panel S) (a : Q ≃ₜ Q) : Q ⊕ Q ⊕ Q → S :=
  Sum.elim p.inner (Sum.elim (p.ring ∘ a) p.outer)

theorem Panel.cont (p : Panel S) (a : Q ≃ₜ Q) : Continuous (p.paste a) :=
  continuous_sum_dom.mpr ⟨p.cin,
    continuous_sum_dom.mpr ⟨p.cmid.comp a.continuous,p.cout⟩⟩

theorem Panel.onto (p : Panel S) (a : Q ≃ₜ Q) : Function.Surjective (p.paste a) := by
  intro x
  rcases p.cover x with ⟨y,h⟩|⟨y,h⟩|⟨y,h⟩
  · exact ⟨.inl y,h⟩
  · exact ⟨.inr (.inl (a.symm y)),(congrArg p.ring (a.apply_symm_apply _)).trans h⟩
  · exact ⟨.inr (.inr y),h⟩

structure Attached (p q : Panel S) (d : Data) : Prop where
  atInner : ∀ u, p.low u = q.low (bound d u)
  atOuter : p.high=q.high

variable {p q : Panel S} {d : Data}

theorem Attached.inner (h : Attached p q d) (x y : Q) :
    p.inner x=p.ring y ↔ q.inner x=q.ring (opened d y) := by
  rw [p.start,q.start]
  have e : (opened d y).val.2=y.val.2 := rfl
  rw [e]
  by_cases k : y.val.2= -1
  · rw [boundary d k,h.atInner]
  · simp [k]

theorem Attached.outer (h : Attached p q d) (x y : Q) :
    p.outer x=p.ring y ↔ q.outer x=q.ring (opened d y) := by
  rw [p.finish,q.finish]
  have e : (opened d y).val.2=y.val.2 := rfl
  rw [e]
  by_cases k : y.val.2=1
  · rw [atTop d k,h.atOuter]
  · simp [k]

theorem Attached.matching (h : Attached p q d) (x y : Q ⊕ Q ⊕ Q) :
    p.paste (Homeomorph.refl _) x=p.paste (Homeomorph.refl _) y ↔
      q.paste (opened d) x=q.paste (opened d) y := by
  rcases x with x|x|x <;> rcases y with y|y|y
  · exact p.iin.eq_iff.trans q.iin.eq_iff.symm
  · exact h.inner x y
  · exact iff_of_false (p.apart _ _) (q.apart _ _)
  · exact eq_comm.trans ((h.inner y x).trans eq_comm)
  · change p.ring x=p.ring y ↔ q.ring (opened d x)=q.ring (opened d y)
    rw [p.cut,q.cut]
    refine ⟨respects d,fun z => ?_⟩
    have t := respects d.inv z
    change joint ((opened d).symm (opened d x)) ((opened d).symm (opened d y)) at t
    simpa using t
  · exact eq_comm.trans ((h.outer y x).trans eq_comm)
  · exact iff_of_false (p.apart _ _).symm (q.apart _ _).symm
  · exact h.outer x y
  · exact p.iout.eq_iff.trans q.iout.eq_iff.symm

end
end HardPetal.Annulus
