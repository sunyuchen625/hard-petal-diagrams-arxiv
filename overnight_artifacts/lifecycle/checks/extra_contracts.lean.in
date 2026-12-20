import Contracted
import FiniteTheorem

/- Independent readers of the public results. The first part uses the
word language only. The second uses the exchange event A ∩ B directly. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega HardPetal.Shield

example {p q : Word} {z : Nat} (hp : IsPetalWord p) (rp : Rigid p) (lp : 1<p.length)
    (hq : IsPetalWord q) (rq : Rigid q) (lq : 5≤q.length) (loc : z<q.length) :
    IsPetalWord (inflate z p q) ∧ Rigid (inflate z p q) :=
  rigid_replacement hp rp lp hq rq lq loc

example {p : Word} {M : Nat} (hp : IsPetalWord p) (h : 9≤M) (o : M%2=1) :
    Opening (anchored (survivor M) p (Omega.word M)) p :=
  ordinary_path hp h o

example {p : Word} {N : Nat} (hp : IsPetalWord p) (safe : Safe p)
    (h : p.length+8≤N) (o : N%2=1) :
    ∃ w : Word, w=anchored (survivor (N-p.length+1)) p (Omega.word (N-p.length+1)) ∧
      IsPetalWord w ∧ w.length=N ∧ (Rigid p → Rigid w) ∧
      (∀ B v, v.length<N → ReachableBounded B w v → N+2≤B) ∧
      (∀ B k v, v.length<N → ReachableWithInsertions B k w v → 1≤k) ∧
      (∃ a b c d e, CyclicEq w a ∧ TPlusStep a b ∧ X b c ∧ D c d ∧ X d e ∧ Down e p) ∧
      Counts w p 1 2 ((N+2-p.length)/2) ∧ Plain (N+2) w p ∧
      ReachableWithInsertions (N+2) 1 w p ∧ HasExcess p.length w 2 ∧
      (∃ a b c, CyclicEq w a ∧ Triple a b ∧ X b c ∧ Down c p) ∧ Once N w p ∧ Enlarged N w p := by
  obtain ⟨w,eq,v,l,r,cost,script,count,path,ins,peak,lower,short,contracted,bounded⟩ :=
    theorem14_fixed hp safe h o
  exact ⟨w,eq,v,l,r,cost,lower,script,count,path,ins,peak,short,contracted,bounded⟩

end HardPetal.Fixed

namespace PetalProbability
open Finset PetalumaBridge HardPetal.Omega
open scoped Classical
noncomputable section

example {m : ℕ} (hm : 2≤m) :
    let N : ℝ := 2*m+5
    let A := ((univ.filter fun q : CyclicCycle m => gapFree q.val).card:ℝ) /
      Fintype.card (CyclicCycle m)
    let R := ((univ.filter fun q : CyclicCycle m => Rigid (toWord q.val)).card:ℝ) /
      Fintype.card (CyclicCycle m)
    let AB := ((univ.filter fun q : CyclicCycle m =>
      gapFree q.val ∧ hasExchange q.val).card:ℝ) / Fintype.card (CyclicCycle m)
    AB=A-R ∧ AB≤3/8*(N*(N+2)/((N-2)*(N-4)*(N-6))) ∧
      |A-Real.exp (-2)|≤(61/28)/N ∧ |A-Real.exp (-2)|≤9/(4*N) ∧
      |R-Real.exp (-2)|≤3/N := by
  have h : (univ.filter fun q : CyclicCycle m => gapFree q.val ∧ hasExchange q.val) =
      (univ.filter fun q : CyclicCycle m => gapFree q.val ∧ ¬Rigid (toWord q.val)) := by
    ext q
    simp only [mem_filter,rigid_iff]
    tauto
  intro N A R AB
  unfold AB
  rw [h]
  exact theorem51_finite hm

end
end PetalProbability
