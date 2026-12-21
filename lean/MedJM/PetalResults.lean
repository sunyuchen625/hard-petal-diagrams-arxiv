import PetalAmbient

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

open MedJM Omega
variable {p q w : Word} {N H e : ℕ}

structure Witness (w p : Word) (N e : ℕ) : Prop where
  cost : Threshold w p N (N+e)
  geometric : Projection (w.length/2) (Board.heights w) w
  embedded : Knot (curve w)
  ambient : Iso (curve w) (curve p)
  spherical : ∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R (curve w) (curve p)
  exact : Minimal p → ExactPeak w p.length e

theorem actual (t : Board.Witness w p N e) (h : 2≤N) : Witness w p N e := by
  have v := t.bound.valid
  exact ⟨t.bound,projection v (by rw [t.bound.size];omega),(realization v).1,
    sound t.bound.type,sphere t.bound.type,fun a => exact_peak (t.excess (minimal_iff.mp a))⟩

theorem theorem14 (u : Minimal p) (b : p.length+8≤N) (o : N%2=1) :
    ∃ w, Witness w p N 2 ∧ OneRun (N+2) w p ∧ ExactPeak w p.length 2 ∧
      (Rigid p → Rigid w) := by
  obtain ⟨w,t,r,k,e⟩ := theorem14_grid (minimal_iff.mp u) b o
  exact ⟨w,actual t (by omega),r,exact_peak k,e⟩

theorem theorem15 (v : IsPetalWord p) (b : 5*p.length+4≤N) (o : N%2=1) :
    ∃ w, Witness w p N 4 ∧ Rigid w ∧
      (∀ B k q, q.length<N → ReachableWithInsertions B k w q → 2≤k) := by
  obtain ⟨w,t,r,e⟩ := theorem15_grid v b o
  exact ⟨w,actual t (by omega),r,e⟩

def Pair (p : Word) (N : ℕ) :=
  ∃ x y, x≠y ∧ Witness x p N 2 ∧ OneRun (N+2) x p ∧ ExactPeak x p.length 2 ∧
    Witness y p N 4 ∧ Rigid y ∧ ExactPeak y p.length 4

theorem both (u : Minimal p) (b : 5*p.length+4≤N) (o : N%2=1) : Pair p N := by
  obtain ⟨x,y,d,t,r,k,s,g,a⟩ := both_grid (minimal_iff.mp u) b o
  exact ⟨x,y,d,actual t (by omega),r,exact_peak k,actual s (by omega),g,exact_peak a⟩

/-- The only premise on the input knot is one petal representative.
It need not be minimal. The conclusion quantifies over the ambient
class of that knot, independently of the move equivalence relation. -/
theorem every (A : Set V) (h : ∃ p, IsPetalWord p ∧ Iso A (curve p)) :
    ∃ p, Minimal p ∧ Iso A (curve p) ∧
      ∀ N, 5*p.length+4≤N → N%2=1 → Pair p N := by
  obtain ⟨w,v,g⟩ := h
  obtain ⟨p,u,t⟩ := exists_least A ⟨_,v,g.trans (grid_curve v).symm⟩
  exact ⟨p,minimal_iff.mpr u,t.trans (grid_curve u.1),fun _ => both (minimal_iff.mpr u)⟩

theorem trivial (b : 9≤N) (o : N%2=1) : Pair [0] N :=
  both (minimal_iff.mpr least_one) b o

theorem omega (b : 9≤N) (o : N%2=1) :
    Rigid (Omega.word N) ∧ (Omega.word N).length=N ∧
    Iso (curve (Omega.word N)) (curve [0]) ∧ ExactPeak (Omega.word N) 1 2 ∧
    ReachableWithInsertions (N+2) 1 (Omega.word N) [0] ∧
    (∀ B k, ReachableWithInsertions B k (Omega.word N) [0] → 1≤k) := by
  obtain ⟨r,e,t,z,v,h⟩ := omega_grid b o
  exact ⟨r,e,(same_type z.1 least_one.1).mpr t,exact_peak z,v,h⟩

end
end HardPetal.Petal
