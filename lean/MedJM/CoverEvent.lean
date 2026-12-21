import CoverPair
import FiniteTheorem

namespace PetalProbability.Events
open HardPetal Chords Block Omega MedJM PetalumaBridge Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev Sample := CyclicCycle
def word (p : Sample m) := toWord p.val

def A (p : Sample m) := gapFree p.val
def B (p : Sample m) := hasExchange p.val
def C (p : Sample m) := 1 ∉ tests (word p)
def D (p : Sample m) := Safe (word p)
def R (p : Sample m) := Rigid (word p)
def H (p : Sample m) := OneCover (word p)

theorem word_valid (p : Sample m) : IsPetalWord (word p) := toWord_isPetalWord _
theorem word_length (p : Sample m) : (word p).length=2*m+5 := toWord_length _

theorem c_r {p : Sample m} (h : C p) : R p := Shield.rigid (word_valid _) h

theorem c_peak {p : Sample m} (h : C p) (q : Word)
    (r : ReachableBounded ((word p).length+2) (word p) q) : (word p).length≤q.length :=
  le_of_not_gt fun e => locks (word_valid _) (by rw [word_length];omega) h e r

theorem r_d {p : Sample m} (h : R p) : D p := by
  intro q g
  obtain ⟨_,_,_,_,rfl⟩ := Rigid.component h (word_valid _) g
  rw [orbitWord_length]

theorem d_a {p : Sample m} (h : D p) : A p := by
  refine (gapFree_iff_noOrbitTMinus _).mpr ?_
  intro u o z d
  have e := (recut_iff_orbit (word_valid p)).mpr o
  have l := tMinusAtHead_length d
  have k := e.length
  have z' : z.length ≤ u.length := by omega
  have v : Safe u := Safe.step h (reach_recut e le_rfl) k
  have := v z (.step _ _ _ le_rfl (.tMinus d) (.refl _ z'))
  omega

theorem r_iff (p : Sample m) : R p ↔ A p ∧ ¬B p := rigid_iff _
theorem h_no_exchange {p : Sample m} (h : H p) : ¬B p := by
  intro b
  obtain ⟨q,o,z,x⟩ := (hasExchange_iff_orbitXMove _).mp b
  exact one_no_exchange (word_valid _) h o z x

theorem h_iff {p : Sample m} (h : H p) : D p ↔ A p :=
  ⟨d_a, fun a => r_d ((r_iff _).mpr ⟨a,h_no_exchange h⟩)⟩

theorem h_both {p : Sample m} (d : D p) (h : H p) {M : ℕ}
    (l : 2*m+5+8≤M) (o : M%2=1) :
    ∃ x y, x≠y ∧ Threshold x (word p) M (M+2) ∧ Rigid x ∧ OneRun (M+2) x (word p) ∧
      Threshold y (word p) M (M+4) ∧ Rigid y ∧ 1∉tests y :=
  both_safe (word_valid _) ((r_iff _).mpr ⟨d_a d,h_no_exchange h⟩) h
    (by rwa [word_length]) o

end
end PetalProbability.Events
