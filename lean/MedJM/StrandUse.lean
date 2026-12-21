import StrandNumber
import TrailTargets

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Grid Chords Petal Space
variable {b : Bool} {m t : ℕ}

variable (l : Shape N D m b)
include l

theorem positive_presented : Presented (positive D (turns D m b)) :=
  (identifies l).choose

theorem same_number : petalNumber _ (presented l.word) =
    petalNumber _ (positive_presented l) := (identifies l).choose_spec

/-- All hypotheses on the parameters in the published estimate, with
the integer part evaluated for both signs. -/
theorem parameters (k : 2≤m) :
    let t := turns D m b
    2≤D ∧ D<t ∧ D.Coprime t ∧ 2*t+1-2*(t/D)=N-2*(m-1) := by
  have f := l.strands
  have a := Nat.mul_le_mul_left D k
  refine ⟨f,by unfold turns;split <;> omega,?_,l.formula⟩
  have x := Nat.gcd_dvd_left D (turns D m b)
  have y := Nat.gcd_dvd_right D (turns D m b)
  have t := Nat.dvd_trans x (Nat.dvd_mul_right D m)
  apply Nat.dvd_one.mp
  generalize D.gcd (turns D m b) = u at t y ⊢
  unfold turns at y
  split at y
  · have z := Nat.dvd_sub y t
    rwa [show D*m+1-D*m=1 by omega] at z
  have z := Nat.dvd_sub t y
  rwa [show D*m-(D*m-1)=1 by omega] at z

/-- Use just the scalar inequality for the particular *positive*
torus knot. The reflected case, the nonminimality witness, and the
lower bound on every actual reduction are derived here. -/
theorem application (a : 3≤D) (k : 2≤m)
    (bound : petalNumber _ (positive_presented l) ≤
      2*turns D m b+1-2*(turns D m b/D)) :
    let w := stride N D
    (∃ p, Least p ∧ Spherical (curve w) (curve p) ∧ p.length≤N-2*(m-1) ∧ p.length<N) ∧
    Blocked w ∧
    (∀ q, ∀ z : Trail.Path w q, Least q → N+4≤z.peak ∧ 2≤z.inserts) ∧
    (∀ r : ReducibleToMinimum w, 4≤excess w r) := by
  rw [←same_number l,l.formula] at bound
  obtain ⟨p,g,s,f⟩ := (Space.minimum (presented l.word)).2
  have u : (stride N D).length=N := stride_length ..
  have y := l.bounds
  have x : p.length<N := by omega
  obtain ⟨c,d,h⟩ := barrier l a k
  have j (q : Word) (e : Least q) (r : related (stride N D) q) : q.length<N :=
    lt_of_le_of_lt (e.2 p g.1 (r.symm.trans s)) x
  have n : ¬ Least (stride N D) := fun e =>
    (not_le_of_gt (j _ e (related.refl _))) u.ge
  refine ⟨⟨p,g,s,f.le.trans bound,x⟩,⟨n,?_⟩,?_,?_⟩
  · rintro ⟨q,e,t⟩
    have := h q _ (j _ e (Space.path l.word t)) t
    omega
  · intro q z e
    have v := h q _ (j _ e (Space.path l.word z.bounded)) z.bounded
    have := z.ceiling
    exact ⟨v,by omega⟩
  exact fun r => (obstruction_value l.word r n c).2 (by omega) d

end
end HardPetal.Strand
