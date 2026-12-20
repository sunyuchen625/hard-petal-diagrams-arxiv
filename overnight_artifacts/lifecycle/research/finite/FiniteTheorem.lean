import ErrorProbability

/-! All three explicit estimates in Theorem 5.1, with the original
cyclic sample space and rigidity predicate, and no probabilistic inputs. -/
namespace PetalProbability
open Finset PetalumaBridge HardPetal.Omega
open scoped Classical
noncomputable section

theorem theorem51_finite {m : ℕ} (hm : 2≤m) :
    let N : ℝ := 2*m+5
    let A := ((univ.filter fun q : CyclicCycle m => gapFree q.val).card:ℝ) /
      Fintype.card (CyclicCycle m)
    let R := ((univ.filter fun q : CyclicCycle m => Rigid (toWord q.val)).card:ℝ) /
      Fintype.card (CyclicCycle m)
    let L := ((univ.filter fun q : CyclicCycle m =>
      gapFree q.val ∧ ¬Rigid (toWord q.val)).card:ℝ) / Fintype.card (CyclicCycle m)
    L=A-R ∧ L≤3/8*(N*(N+2)/((N-2)*(N-4)*(N-6))) ∧
      |A-Real.exp (-2)|≤(61/28)/N ∧ |A-Real.exp (-2)|≤9/(4*N) ∧
      |R-Real.exp (-2)|≤3/N := by
  intro N A R L
  let A₀:=univ.filter fun q : CyclicCycle m => gapFree q.val
  let R₀:=univ.filter fun q : CyclicCycle m => Rigid (toWord q.val)
  let L₀:=univ.filter fun q : CyclicCycle m => gapFree q.val ∧ ¬Rigid (toWord q.val)
  have sub : R₀ ⊆ A₀ := by
    intro q h
    exact mem_filter.mpr ⟨mem_univ _,((rigid_iff _).mp (mem_filter.mp h).2).1⟩
  have eq : L₀=A₀ \ R₀ := by
    ext q
    simp [L₀,A₀,R₀]
  have l : L=A-R := by
    unfold L A R
    rw [← sub_div]
    have a : (L₀.card:ℝ)=A₀.card-(R₀.card:ℝ) := by
      rw [eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    exact congrArg (fun x : ℝ => x/Fintype.card (CyclicCycle m)) a
  have loss:=Match.cyclic_loss hm
  have ha:=Switch.cyclic_avoid_stated hm
  refine ⟨l,loss,Switch.cyclic_avoid hm,ha,?_⟩
  refine combine_bounds hm A R (by unfold R; positivity) ?_ ha ?_
  · have p : 0≤L := by unfold L; positivity
    linarith
  · rw [← l]
    exact loss

end
end PetalProbability
#print axioms PetalProbability.theorem51_finite
