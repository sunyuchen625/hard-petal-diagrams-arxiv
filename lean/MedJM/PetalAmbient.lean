import PetalProjection
import BoardDoubling

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

open MedJM Omega
variable {p q w : Word} {N H e : ℕ}

theorem step (h : IsPetalWord p) (a : StepM p q) : Iso (curve p) (curve q) :=
  (grid_curve h).symm.trans ((Board.step h a).trans (grid_curve (a.preserves_isPetalWord h)))

theorem sound (a : Same p q) : Iso (curve p) (curve q) := by
  induction a with
  | rel _ _ u => exact step u.1 u.2
  | refl _ => exact reflexive (poly_curve _)
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem sphere (a : Same p q) :
    ∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R (curve p) (curve q) :=
  CompactSphere.transfer (compact_poly (poly_curve _)) (sound a)

theorem path (v : IsPetalWord p) (a : ReachableBounded H p q) :
    Iso (curve p) (curve q) ∧
    (∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R (curve p) (curve q)) :=
  ⟨sound (path_same v a),sphere (path_same v a)⟩

theorem same_type (v : IsPetalWord p) (u : IsPetalWord q) :
    Iso (curve p) (curve q) ↔ Iso (diagram p) (diagram q) :=
  ⟨fun t => (grid_curve v).trans (t.trans (grid_curve u).symm),
    fun t => (grid_curve v).symm.trans (t.trans (grid_curve u))⟩

theorem torus (h : 1≤k) :
    Iso (curve (linearWord (2*k))) (Torus.target (2*k+1) true) ∧
    Iso (curve (linearWord (2*k+1))) (Torus.target (2*k+1) false) ∧
    (∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R
      (curve (linearWord (2*k))) (Torus.target (2*k+1) true)) ∧
    (∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R
      (curve (linearWord (2*k+1))) (Torus.target (2*k+1) false)) := by
  have a := (grid_curve (linearWord_isPetalWord _)).symm.trans (theorem12_knot h).1
  have b := (grid_curve (linearWord_isPetalWord _)).symm.trans (theorem12_knot h).2.1
  exact ⟨a,b,CompactSphere.transfer (compact_poly (poly_curve _)) a,
    CompactSphere.transfer (compact_poly (poly_curve _)) b⟩

def Minimal (p : Word) := IsPetalWord p ∧
  ∀ q, IsPetalWord q → Iso (curve p) (curve q) → p.length≤q.length

theorem minimal_iff : Minimal p ↔ Least p :=
  ⟨fun a => ⟨a.1,fun _ v b => a.2 _ v ((same_type a.1 v).mpr b)⟩,
   fun a => ⟨a.1,fun _ v b => a.2 _ v ((same_type a.1 v).mp b)⟩⟩

def ExactPeak (w : Word) (n e : ℕ) := IsPetalWord w ∧
  (∀ q, IsPetalWord q → Iso (curve w) (curve q) → n≤q.length) ∧
  (∃ q, Minimal q ∧ Iso (curve w) (curve q) ∧ q.length=n) ∧
  ∀ B, (∃ q, Minimal q ∧ ReachableBounded B w q) ↔ w.length+e ≤ B

theorem exact_peak (b : Board.Excess w n e) : ExactPeak w n e := by
  obtain ⟨v,k,⟨q,a,t,r⟩,g⟩ := b
  exact ⟨v,fun _ u s => k _ u ((same_type v u).mp s),
    ⟨_,minimal_iff.mpr a,(same_type v a.1).mpr t,r⟩,by simp only [minimal_iff,g,implies_true]⟩

end
end HardPetal.Petal
