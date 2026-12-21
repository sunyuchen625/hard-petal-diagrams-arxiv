import BraidFactors
import TrailTargetPair

namespace HardPetal.MedJM.Braided
open Chords Block Omega Shield
variable {p q : Word} {s d k i t N : ℕ}

open Trail Space

/-- A check of order and indexing against the three worked examples
following Lee and Lee's Proposition 4.12. -/
theorem examples :
    original (recipe 5 7)=[7,12,6,11,5,10,4,13,3,9,2,8,1] ∧
    original (recipe 5 8)=[8,13,7,12,6,14,5,11,4,10,3,15,2,9,1] ∧
    original (recipe 5 9)=[9,14,8,13,7,15,6,12,5,16,4,11,3,17,2,10,1] := by
  decide +kernel

def Pair (p : Word) (N : ℕ) : Prop :=
  1∉tests p ∧ ∃ x y, x≠y ∧ Rigid x ∧ Rigid y ∧ TwoAt p x N ∧ FourAt p y N ∧
    (Least p → Values x N 2 ∧ Values y N 4)

theorem pair (g : IsPetalWord p) (t : 1∉tests p) (l : p.length+8≤N) (o : N%2=1) :
    Pair p N := by
  have w : Safe p := by
    intro v a
    obtain ⟨_,_,_,_,rfl⟩ := (Shield.rigid g t).component g a
    rw [orbitWord_length]
  obtain ⟨x,y,n,h,j,u⟩ := both_rigid g w ((cover_one g).mpr (no_bad_cover g t)) l o
  exact ⟨t,x,y,n,h,u.rigid,j,u,fun z => ⟨j.value z,u.value z⟩⟩

/-- The last paragraph of Section 4, at the two concrete diagrams.
The external torus-knot identification and sharp petal-number bounds are
not assumptions of the combinatorial statement. -/
theorem application (a : 2≤s) (b : s<t) (c : Nat.Coprime s t)
    (l : 2*t-2*(t/s)+1+8≤N) (o : N%2=1) :
    let p := recipe s t
    IsPetalWord p ∧ p.length=2*t-2*(t/s)+1 ∧
    Pair p N ∧ Pair (compWord p) N ∧ (Least p → Least (compWord p)) := by
  have h := representative a b c
  have j := h.size
  have f := Nat.div_le_self t s
  exact ⟨h.valid,by omega,pair h.valid h.no_bad (by omega) o,
    pair h.valid.compWord (by rw [mirror_runs h.valid];exact h.no_bad)
      (by rw [compWord_length];omega) o, Least.mirror⟩

end HardPetal.MedJM.Braided
