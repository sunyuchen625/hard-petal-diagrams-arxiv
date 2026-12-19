import HardPetal.OmegaWords

/-! The two residue columns of S2, as functions of the printed row index.
The proofs apply to the actual cyclic edge (including the closing edge).
They do not use the candidate classification. -/
namespace HardPetal.Omega

def plusResidue (k j : Nat) : Nat :=
  if j = 0 then 11
  else if j < 2*k-6 then if j%2 = 1 then 9 else 11
  else if j = 2*k-6 then 11
  else if j = 2*k-5 then 2*k+6
  else if j = 2*k-4 then 8
  else if j = 2*k-3 then 11
  else if j = 2*k-2 then 10
  else if j = 2*k-1 then if 4 ≤ k then 5 else 3
  else if j < 4*k-7 then if j%2 = 0 then 9 else 7
  else if j = 4*k-7 then 5
  else if j = 4*k-6 then 2*k+6
  else if j = 4*k-5 then 7
  else if j = 4*k-4 then 8
  else if j = 4*k-3 then 11
  else if j = 4*k-2 then (2*k+14)%(4*k+1)
  else if j = 4*k-1 then (2*k+15)%(4*k+1)
  else 9

def minusResidue (k j : Nat) : Nat :=
  if j = 0 then 2*k+4
  else if j < 2*k-5 then if j%2 = 1 then 11 else 9
  else if j = 2*k-5 then 11
  else if j = 2*k-4 then 8
  else if j = 2*k-3 then 11
  else if j = 2*k-2 then 10
  else if j = 2*k-1 then (2*k+11)%(4*k-1)
  else if j = 2*k then 2*k+7
  else if j = 2*k+1 then 7
  else if j = 2*k+2 then 8
  else if j = 2*k+3 then 11
  else if j = 2*k+4 then (2*k+11)%(4*k-1)
  else if j = 2*k+5 then 5
  else if j%2 = 0 then 9 else 7

private theorem residue {x n r : Nat} (h : r < n) (hx : x = r ∨ x = n+r) :
    x % n = r := by
  rcases hx with rfl|rfl
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.add_sub_cancel_left,Nat.mod_eq_of_lt h]

local macro "closeResidue" : tactic => `(tactic|
  (simp (disch := first | trivial | omega) only [↓ite_eq_left, ↓ite_eq_right, ite_true, ite_false]
   all_goals first | apply residue <;> omega | congr 1 <;> omega))

set_option maxHeartbeats 5000000 in
theorem plus_edge_sum {k j : Nat} (hk : 3 ≤ k) (hj : j < 4*k+1) :
    ((plusEdge k j).1 + (plusEdge k j).2) % (4*k+1) = plusResidue k j := by
  have e := plusEdge_cases hk hj
  generalize (plusEdge k j).1 = a, (plusEdge k j).2 = b at e ⊢
  cases e <;> (as_aux_lemma => unfold plusResidue; closeResidue)

set_option maxHeartbeats 5000000 in
theorem minus_edge_sum {k j : Nat} (hk : 5 ≤ k) (hj : j < 4*k-1) :
    ((minusEdge k j).1 + (minusEdge k j).2) % (4*k-1) = minusResidue k j := by
  have e := minusEdge_cases hk hj
  generalize (minusEdge k j).1 = a, (minusEdge k j).2 = b at e ⊢
  cases e <;> (as_aux_lemma => unfold minusResidue; closeResidue)

/-- The even-indexed suffix in Table S3 includes the closing edge. -/
theorem closing_minus {k : Nat} (hk : 5 ≤ k) :
    let i := k-4
    2*k+6+2*i = 4*k-2 ∧
    minusEdge k (2*k+6+2*i) = (2*k+1-2*i, (2*k+7+2*i)%(4*k-1)) ∧
    (2*k+1-2*i, (2*k+7+2*i)%(4*k-1)) = (9,0) := by
  dsimp
  rw [show 2*k+6+2*(k-4)=4*k-2 by omega,minus_edge_value hk .row16,
    show 2*k+1-2*(k-4)=9 by omega,show 2*k+7+2*(k-4)=4*k-1 by omega,Nat.mod_self]
  exact ⟨rfl,rfl,rfl⟩

theorem small_residues :
    ([3,4,5,6,7].map fun k => (plusResidue k (4*k-2),plusResidue k (4*k-1))) =
      [(7,8),(5,6),(3,4),(1,2),(28,0)] ∧
    ([5,6].map fun k => (minusResidue k (2*k-1),minusResidue k (2*k),minusResidue k 0)) =
      [(2,17,14),(0,19,16)] := by decide

#print axioms plus_edge_sum
#print axioms minus_edge_sum
#print axioms closing_minus
#print axioms small_residues
end HardPetal.Omega
