import HardPetal.OmegaReductionPrefix
import HardPetal.OmegaReductionShape
import HardPetal.OmegaRigidity
import HardPetal.UnknotSpectrum

namespace HardPetal.Omega

/-- One insertion, two exchanges separated by a deletion, and further deletions reduce the positive branch to [0]. -/
theorem plus_one_insertion {k : Nat} (hk : 3 ≤ k) :
    ReachableWithInsertions (4*k+1+2) 1 (plusWord k) [0] := by
  by_cases h : k = 3
  · subst k
    have pref := reduction_prefix_one [1] [0] [2] (by decide) (by decide)
    have last := delete_pair_nonincreasing [] [2] 1 0 (by decide)
    exact pref.append_nonincreasing last
  · obtain ⟨t, rfl⟩ : ∃ t, k = t+4 := ⟨k-4, by omega⟩
    obtain ⟨P,Q,R,src,odd,tail⟩ := plus_shape t
    have len : (reductionWord P Q R).length = 4*(t+4)+1 := by rw [← src]; simp [plusWord]
    have pref := reduction_prefix_one P Q R odd (by rw [len]; omega)
    rw [← src, tail] at pref
    simpa [plusWord] using pref.append_nonincreasing (plusTail_nonincreasing t)

theorem minus_one_insertion {k : Nat} (hk : 5 ≤ k) :
    ReachableWithInsertions (4*k-1+2) 1 (minusWord k) [0] := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t+5 := ⟨k-5, by omega⟩
  obtain ⟨P,Q,R,src,odd,tail⟩ := minus_shape t
  have len : (reductionWord P Q R).length = 4*(t+5)-1 := by rw [← src]; simp [minusWord]
  have pref := reduction_prefix_one P Q R odd (by rw [len]; omega)
  rw [← src, tail] at pref
  simpa [minusWord] using pref.append_nonincreasing (minusTail_nonincreasing t)

theorem plus_reduces {k : Nat} (hk : 3 ≤ k) :
    ReachableBounded (4*k+1+2) (plusWord k) [0] := (plus_one_insertion hk).bounded

theorem minus_reduces {k : Nat} (hk : 5 ≤ k) :
    ReachableBounded (4*k-1+2) (minusWord k) [0] := (minus_one_insertion hk).bounded

/-- The word Ω_N of Section 4, on its stated domain of odd lengths N ≥ 9. -/
def word (N : Nat) : Word :=
  if N = 9 then omega9Word else if N = 11 then omega11Word else if N = 15 then omega15Word
  else if N%4 = 1 then plusWord (N/4) else minusWord ((N+1)/4)

private theorem leastPeak_of_rigid {N : Nat} {p : Word} (hn : p.length = N) (hN : 1 < N)
    (hp : IsPetalWord p) (rigid : Rigid p) (upper : ReachableBounded (N+2) p [0]) :
    HasLeastPeak 1 p (N+2) := by
  subst N
  apply HasLeastPeak.of_odd_cap (n := 1) hp.1 hp rfl upper
  intro v hv path
  obtain ⟨r,s,rev,_,rfl⟩ := rigid.component hp path
  rw [orbitWord_length] at hv
  omega

private theorem spectrum {N : Nat} (hN : 9 ≤ N) (odd : N%2 = 1) :
    (word N).length = N ∧ ReachableWithInsertions (N+2) 1 (word N) [0] ∧
    HasLeastPeak 1 (word N) (N+2) := by
  by_cases h9 : N = 9
  · subst N
    exact ⟨rfl, omega9_one_insertion, HasLeastPeak.of_odd_cap (B := 9) odd
      ((isPetalWordB_true_iff omega9Word).mp (by decide)) rfl omega9_one_insertion.bounded
      (fun v hv => omega9_excess_two.2 v (by omega))⟩
  by_cases h11 : N = 11
  · subst N
    exact ⟨rfl, omega11_one_insertion, HasLeastPeak.of_odd_cap (B := 11) odd
      ((isPetalWordB_true_iff omega11Word).mp (by decide)) rfl omega11_one_insertion.bounded
      (fun v hv => omega11_excess_two.2 v (by omega))⟩
  by_cases h15 : N = 15
  · subst N
    exact ⟨rfl, omega15_one_insertion, HasLeastPeak.of_odd_cap (B := 15) odd
      ((isPetalWordB_true_iff omega15Word).mp (by decide)) rfl omega15_one_insertion.bounded
      (fun v hv => omega15_excess_two.2 v (by omega))⟩
  by_cases pos : N%4 = 1
  · simp only [word, h9, h11, h15, pos, ↓reduceIte]
    have hk : 3 ≤ N/4 := by omega
    have len : (plusWord (N/4)).length = N := by simp [plusWord]; omega
    have upper := plus_one_insertion hk
    rw [show 4*(N/4)+1=N by omega] at upper
    exact ⟨len, upper, leastPeak_of_rigid len (by omega) (plusWord_valid hk) (plus_rigid hk) upper.bounded⟩
  · simp only [word, h9, h11, h15, pos, ↓reduceIte]
    have hk : 5 ≤ (N+1)/4 := by omega
    have len : (minusWord ((N+1)/4)).length = N := by simp [minusWord]; omega
    have upper := minus_one_insertion hk
    rw [show 4*((N+1)/4)-1=N by omega] at upper
    exact ⟨len, upper, leastPeak_of_rigid len (by omega) (minusWord_valid hk) (minus_rigid hk) upper.bounded⟩

/-- Sharpness for the specified endpoint, for every cap including even caps. -/
theorem peak_to_zero {N : Nat} (hN : 9 ≤ N) (odd : N%2 = 1) (B : Nat) :
    ReachableBounded B (word N) [0] ↔ N+2 ≤ B := by
  obtain ⟨_, upper, peak⟩ := spectrum hN odd
  exact ⟨fun path => (peak B).mp ⟨[0], rfl, path⟩, fun bound => upper.bounded.mono bound⟩

theorem excess_two {N : Nat} (hN : 9 ≤ N) (odd : N%2 = 1) : HasExcess 1 (word N) 2 := by
  obtain ⟨len, _, peak⟩ := spectrum hN odd
  simpa [HasExcess, len] using peak

/-- The insertion lower bound holds for paths of arbitrary peak. -/
theorem requires_insertion {N B k : Nat} (hN : 9 ≤ N) (odd : N%2 = 1)
    (path : ReachableWithInsertions B k (word N) [0]) : 1 ≤ k := by
  have bound := (excess_two hN odd _).mp ⟨[0], rfl, path.bounded_by_count⟩
  omega

theorem min_insertions {N : Nat} (hN : 9 ≤ N) (odd : N%2 = 1) :
    HasMinInsertions (N+2) (word N) (· = [0]) 1 :=
  ⟨⟨[0], rfl, (spectrum hN odd).2.1⟩, by rintro k _ rfl path; exact requires_insertion hN odd path⟩

end HardPetal.Omega
