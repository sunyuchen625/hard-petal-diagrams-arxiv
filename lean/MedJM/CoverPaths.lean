import CoverSize
import TrailTargetPair
import Theorem51

namespace PetalProbability.Events
open HardPetal Chords Block Omega MedJM PetalumaBridge Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal.Trail
variable {p : Sample m}

def noRemoval (p : Sample m) :=
  ∀ q, InDihedralOrbit (word p) q → ∀ z, ¬TMinusAtHead q z

def exchange (p : Sample m) :=
  ∃ q, InDihedralOrbit (word p) q ∧ ∃ z, XMoveAtZero q z

def noIsolated (p : Sample m) :=
  ∀ q, CyclicEq (word p) q → ∀ a b, (a,b)∈pairsAtZero q →
    ∃ e∈pairsAtZero q, side a b e.1≠side a b e.2

theorem a_cut (p : Sample m) : A p ↔ noRemoval p :=
  gapFree_iff_noOrbitTMinus _

theorem b_cut (p : Sample m) : B p ↔ exchange p :=
  hasExchange_iff_orbitXMove _

theorem r_cut (p : Sample m) : R p ↔ noRemoval p ∧ ¬exchange p :=
  (r_iff p).trans (and_congr (a_cut p) (not_congr (b_cut p)))

theorem c_cut (p : Sample m) : C p ↔ noIsolated p := by
  unfold C noIsolated
  rw [tests_iff (word_valid p).1]
  simp [isolated]

theorem locked_path (c : noIsolated p) (q : Word) (t : Path (word p) q)
    (f : q.length<2*m+5) : 2*m+5+4≤t.peak ∧ 2≤t.inserts := by
  have a := word_valid p
  have l := word_length p
  have := Chords.first_peak a (by omega) ((c_cut p).mpr c)
    (by omega : q.length<(word p).length) t.bounded
  have := t.ceiling
  omega

/-- The two prescribed-target paths after Theorem 5.1, on the
very sample space of its probabilities. -/
theorem h_paths (d : noDescent p) (k : h p=1) {M : ℕ} (l : 2*m+5+8≤M) (o : M%2=1) :
    ∃ x y, x≠y ∧ Rigid x ∧ TwoAt (word p) x M ∧ FourAt (word p) y M :=
  both_rigid (word_valid p) ((d_path p).mpr d) k (by rwa [word_length]) o

open Chance Asymptotics Filter in
theorem path51 :
    ((fun m => prob (m:=m) (fun q => noRemoval q ∧ exchange q) -
      Real.exp (-2)*(1/N m+3/(2*(N m)^2))) =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => prob (m:=m) (fun q => noRemoval q ∧ ¬exchange q) -
      Real.exp (-2)*(1-5/N m-3/(2*(N m)^2))) =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => prob (m:=m) noDescent - Real.exp (-2)*(1-4/N m-6/(N m)^2))
      =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => prob (m:=m) noIsolated - Real.exp (-3))
      =O[atTop] (fun m => (N m)⁻¹)) ∧
    ∀ m, 2≤m →
      prob (m:=m) (fun q => noRemoval q ∧ exchange q) ≤
        3/8*(N m*(N m+2)/((N m-2)*(N m-4)*(N m-6))) ∧
      |prob (m:=m) noRemoval - Real.exp (-2)|≤9/(4*N m) ∧
      |prob (m:=m) (fun q => noRemoval q ∧ ¬exchange q) - Real.exp (-2)|≤3/N m := by
  have a (m : ℕ) : prob (m:=m) noRemoval=avoid m :=
    prob_congr fun p => (a_cut p).symm
  have b (m : ℕ) : prob (m:=m) (fun q => noRemoval q ∧ exchange q)=Events.loss m :=
    prob_congr fun p => and_congr (a_cut p).symm (b_cut p).symm
  have r (m : ℕ) : prob (m:=m) (fun q => noRemoval q ∧ ¬exchange q)=rigid m :=
    prob_congr fun p => (r_cut p).symm
  have c (m : ℕ) : prob (m:=m) noIsolated=locked m :=
    prob_congr fun p => (c_cut p).symm
  have d (m : ℕ) : prob (m:=m) noDescent=stable m :=
    prob_congr fun p => (d_path p).symm
  simp only [a,b,r,c,d]
  exact theorem51
end
end PetalProbability.Events
