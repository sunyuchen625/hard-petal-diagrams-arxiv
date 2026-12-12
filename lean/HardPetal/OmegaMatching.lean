import HardPetal.Moves
import HardPetal.OmegaTable

namespace HardPetal.Omega

/-- A height rotation by a reduced residue. -/
def spin (N r x : Nat) : Nat := if x + r < N then x + r else x + r - N

theorem spin_lt {N r x : Nat} (hr : r < N) (hx : x < N) : spin N r x < N := by
  unfold spin; split <;> omega

/-- Index of the first endpoint of a pair after cutting the index cycle at b. -/
def Paired (N b j : Nat) : Prop :=
  (if b ≤ j then j - b else j + N - b) % 2 = 1

def Distinguished (N r m w : Nat) (e f : Nat × Nat) : Prop :=
  (samePair (spin N r e.1) (spin N r e.2) m (w+1) = true ∧
   samePair (spin N r f.1) (spin N r f.2) (m+1) w = true) ∨
  (samePair (spin N r f.1) (spin N r f.2) m (w+1) = true ∧
   samePair (spin N r e.1) (spin N r e.2) (m+1) w = true)

def BlockedRow (N b r m w : Nat) (edge : Nat → Nat × Nat) : Prop :=
  ∃ t, t < N ∧ Paired N b t ∧
    validOtherPair m w (spin N r (edge t).1) (spin N r (edge t).2) = false

theorem spin_suc_of_unit {N r a b : Nat} (_hr : r < N) (ha : a < N) (hb : b < N)
    (h : spin N r a + 1 = spin N r b) : Suc N a b := by
  unfold spin at h
  unfold Suc
  split at h <;> split at h <;> omega

/-- A height rotation by r, optional simultaneous reflection, then an index rotation. -/
def orbitWord (p : Word) (r s : Nat) (rev : Bool) : Word :=
  let shifted := p.map (spin p.length r)
  rotPos s (if rev then symWord shifted else shifted)

theorem orbitWord_length (p : Word) (r s : Nat) (rev : Bool) :
    (orbitWord p r s rev).length=p.length := by
  cases rev <;> simp [orbitWord]

end HardPetal.Omega
