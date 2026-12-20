import EvenSide

/-! The improved exchange bound, on exactly the same cyclic words and
rigidity predicate as PetalumaBridge.cyclic_exchangeLoss. -/
namespace PetalProbability.Match
open Finset PetalumaBridge HardPetal.Omega
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem count_markings (m : ℕ) {N : ℝ} (h : N=2*(m:ℝ)+5) :
    (Fintype.card (Marking m) : ℝ) * (2*m).factorial / (2*m+5).factorial =
      N/((N-2)*(N-4)) := by
  have hp : (0:ℝ) < (2*m).factorial := by exact_mod_cast Nat.factorial_pos _
  subst N
  simp only [Marking, Height, Order, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Nat.factorial_succ]
  push_cast
  rw [show 2*(m:ℝ)+5-2=2*m+3 by ring, show 2*(m:ℝ)+5-4=2*m+1 by ring]
  field_simp
  ring

theorem linear_loss (hm : 2≤m) :
    let N : ℝ := 2*m+5
    ((loss m).card:ℝ) / Fintype.card (Cycle m) ≤
      3/8 * (N*(N+2)/((N-2)*(N-4)*(N-6))) := by
  intro N
  rw [show Fintype.card (Cycle m)=(2*m+5).factorial by
    simp [Cycle,Height,Fintype.card_perm]]
  have card := (Nat.cast_le (α:=ℝ)).mpr (loss_card m)
  rw [Nat.cast_mul] at card
  refine (div_le_div_of_nonneg_right
    (card.trans (mul_le_mul_of_nonneg_left (admissible_fraction hm) (by positivity)))
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (sharpFactor hm (N:=N) rfl) (by norm_num))
  rw [← count_markings m (N:=N) rfl,show N-3=2*(m:ℝ)+2 by dsimp [N]; ring]
  ring

theorem orbit0 (p : Cycle m) (s : Height m) :
    orbitPerm p 0 s.val false=(Equiv.addLeft s).trans p := by
  apply Equiv.ext
  intro x
  simp [orbitPerm]

theorem shift_A (p : Cycle m) (s : Height m) :
    gapFree ((Equiv.addLeft s).trans p) ↔ gapFree p := by
  rw [← orbit0]
  exact gapFree_orbitPerm _ _ _ _

theorem shift_B (p : Cycle m) (s : Height m) :
    hasExchange ((Equiv.addLeft s).trans p) ↔ hasExchange p := by
  rw [← orbit0]
  exact hasExchange_orbitPerm _ _ _ _

theorem cyclic_loss (hm : 2≤m) :
    let N : ℝ := 2*m+5
    ((univ.filter fun q : CyclicCycle m =>
        gapFree q.val ∧ ¬Rigid (toWord q.val)).card:ℝ) / Fintype.card (CyclicCycle m) ≤
      3/8 * (N*(N+2)/((N-2)*(N-4)*(N-6))) := by
  let P : Cycle m → Prop := fun p => gapFree p ∧ hasExchange p
  have prob:=cyclic_prob_eq P fun p s => by dsimp [P]; rw [shift_A,shift_B]
  intro N
  refine le_trans (le_of_eq ?_) (linear_loss hm)
  refine Eq.trans ?_ (Eq.trans prob ?_)
  · apply congrArg (· / _); apply congrArg Nat.cast; apply congrArg Finset.card
    ext q; simp only [mem_filter,mem_univ,true_and,P,rigid_iff]; tauto
  · apply congrArg (· / _); apply congrArg Nat.cast; apply congrArg Finset.card
    ext q; simp [P,loss]

end
end PetalProbability.Match
#print axioms PetalProbability.Match.cyclic_loss
