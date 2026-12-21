import CoverPair

namespace HardPetal.MedJM
open Chords Block Omega Shield
variable {p q : Word} {N : ℕ}

/-- Zero-based version of the representative at the end of Section 4,
read in the direction used there. No ordering of the other high labels. -/
structure Alternating (p : Word) (d : ℕ) : Prop where
  valid : IsPetalWord p
  count : 2≤d
  size : p.length=2*d+1
  low : ∀ i, i≤d → p[2*i]! = i
  high : ∀ i, i<d → d<p[2*i+1]!
  first : p[1]! = d+1

namespace Alternating
variable {d a b : ℕ}

def Link (d x y : ℕ) : Prop :=
  (x=0 ∧ y=d) ∨
  (x≤d ∧ d<y ∧ (x=0 → y=d+1) ∧ (y=d+1 → x≤1))

theorem entry (h : Alternating p d) (i : ℕ) (k : i<d) :
    (p[2*i+1]! = d+1 → i=0) := by
  intro e
  have s := h.size
  have a : 2*i+1<p.length := by omega
  have b : 1<p.length := by omega
  have g : p[2*i+1]! = p[1]! := e.trans h.first.symm
  rw [getElem!_pos p _ a,getElem!_pos p _ b] at g
  have := (List.Nodup.getElem_inj_iff h.valid.nodup).mp g
  omega

theorem links (h : Alternating p d) (g : edge p a b) :
    Link d (min a b) (max a b) := by
  obtain ⟨t,⟨k,r⟩⟩ := g
  have n := h.size
  have z := h.count
  have u (i) (hi : i<2) :
      (a::b::t)[i]! = p[(i+k)%p.length]! := by
    have l : 0<p.length := by omega
    rw [←r,getElem!_pos _ _ (by simp;omega),rotPos_getElem l,getElem!_pos p _ (Nat.mod_lt _ l)]
  let j := k%p.length
  have hj : j<p.length := Nat.mod_lt _ (by omega)
  have a₀ : a=p[j]! := by simpa [j] using u 0 (by decide)
  have a₁ : b=p[(j+1)%p.length]! := by simpa [j,Nat.mod_add_mod,add_comm] using u 1 (by decide)
  rw [a₀,a₁]
  by_cases last : j=2*d
  · rw [last,show (2*d+1)%p.length=0 by rw [n,Nat.mod_self],h.low d le_rfl]
    have e := h.low 0 (by omega)
    simp [Link,show p[0]! = 0 from e]
  have k' : j+1<p.length := by omega
  rw [Nat.mod_eq_of_lt k']
  let i := j/2
  have t : i<d := by unfold i;omega
  have e := h.entry i t
  have f := h.high i t
  rcases show j=2*i ∨ j=2*i+1 by unfold i; omega with l|l
  · rw [l,h.low i t.le]
    have a : i=0 → p[2*i+1]! = d+1 := by intro e0; rw [e0]; exact h.first
    unfold Link
    omega
  · rw [l,show 2*i+1+1=2*(i+1) by omega,h.low (i+1) t]
    unfold Link
    omega

end Alternating

end HardPetal.MedJM
