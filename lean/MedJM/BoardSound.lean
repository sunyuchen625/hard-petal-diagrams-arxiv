import BoardContact
import WarpS3

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open MedJM
variable {p q : Word} {B : ℕ}

theorem crossing_exchange (hp : IsPetalWord p) (e : XMoveAtZero p q) :
    Iso (diagram p) (diagram q) := by
  have v := hp.xMoveAtZero e
  obtain ⟨m,w,i,j,rfl,t⟩ := positions hp e
  by_cases left : touch p m w i j
  · exact contact hp v t.gap left t.right (.inl ⟨t.outer,t.inner⟩)
  by_cases right : touch p m w j i
  · exact contact hp v t.gap right t.left (.inr ⟨t.outer,t.inner⟩)
  exact t.interior v left right

/-- Every generator acts by compactly supported ambient PL isotopy
of the concrete grid. There is no invariance or knot oracle. -/
theorem step (hp : IsPetalWord p) (e : StepM p q) :
    Iso (diagram p) (diagram q) := by
  cases e with
  | cyclic c => exact recut hp c
  | rot => exact rotate_height hp
  | sym => exact reflect_word hp
  | tPlus i => exact insertion hp i
  | tMinus d => exact deletion hp d
  | xMove g => exact crossing_exchange hp g

theorem sound (e : Same p q) : Iso (diagram p) (diagram q) := by
  induction e with
  | rel _ _ u => exact step u.1 u.2
  | refl _ => exact reflexive (poly_diagram _)
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem path (hp : IsPetalWord p) (e : ReachableBounded B p q) :
    Iso (diagram p) (diagram q) := sound (path_same hp e)

theorem sphere (e : Same p q) :
    ∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R (diagram p) (diagram q) :=
  CompactSphere.transfer (compact_poly (poly_diagram _)) (sound e)

end
end HardPetal.Board
