import PrintedTables
import Residues

namespace HardPetal.MedJM.Columns
open Omega
variable {k j a b r t u v ℓ d : ℕ}
set_option maxHeartbeats 5000000

private theorem fields (hk : 5≤k) (x : EdgesMinus k j a b r) :
    j<4*k-1 ∧ MinusEdgeCase k j a b ∧ r=minusResidue k j := by
  refine ⟨?_,?_,?_⟩
  · cases x <;> omega
  · cases x
    · exact .row0
    · exact (.row1 ‹_›)
    · exact (.row2 ‹_›)
    · exact .row3
    · exact .row4
    · exact .row5
    · exact .row6
    · exact .row7
    · exact .row8
    · exact .row9
    · exact .row10
    · exact .row11
    · exact .row12
    · exact .row13
    · rename_i i b
      by_cases e : i+4=k
      · rw [show 2*k+6+2*i=4*k-2 by omega,show 2*k+1-2*i=9 by omega,
          show 2*k+7+2*i=4*k-1 by omega,Nat.mod_self]
        exact .row16
      rw [Nat.mod_eq_of_lt (show 2*k+7+2*i<4*k-1 by omega)]
      exact .row14 (by omega)
    · exact (.row15 ‹_›)
  · cases x <;> (as_aux_lemma =>
      unfold minusResidue
      simp (disch := first | trivial | omega) only [↓ite_eq_left, ↓ite_eq_right])

private theorem include_row (hk : 5≤k) (x : MinusEdgeCase k j a b) :
    EdgesMinus k j a b (minusResidue k j) := by
  cases x <;> unfold minusResidue <;>
    simp (disch := first | trivial | omega) only [↓ite_eq_left, ↓ite_eq_right]
  · exact .row0
  · exact (.row1 ‹_›)
  · exact (.row2 ‹_›)
  · exact .row3
  · exact .row4
  · exact .row5
  · exact .row6
  · exact .row7
  · exact .row8
  · exact .row9
  · exact .row10
  · exact .row11
  · exact .row12
  · exact .row13
  · rename_i i b
    have e := EdgesMinus.row14 (i:=i) (k:=k) (by omega)
    rw [Nat.mod_eq_of_lt (show 2*k+7+2*i<4*k-1 by omega)] at e
    exact e
  · exact (.row15 ‹_›)
  · have e := EdgesMinus.row14 (i:=k-4) (k:=k) (by omega)
    rw [show 2*k+6+2*(k-4)=4*k-2 by omega,show 2*k+1-2*(k-4)=9 by omega,
      show 2*k+7+2*(k-4)=4*k-1 by omega,Nat.mod_self] at e
    exact e

/-- Both directions, including every endpoint of the printed ranges. -/
theorem minus_table (hk : 5≤k) :
    EdgesMinus k j a b r ↔ j<4*k-1 ∧ minusEdge k j=(a,b) ∧ (a+b)%(4*k-1)=r := by
  constructor
  · intro e
    obtain ⟨l,c,t⟩ := fields hk e
    have d := minus_edge_value hk c
    have w := minus_edge_sum hk l
    rw [d] at w
    exact ⟨l,d,w.trans t.symm⟩
  rintro ⟨l,g,rfl⟩
  have t := include_row hk (minusEdge_cases hk l)
  rw [←minus_edge_sum hk l,g] at t
  exact t

end HardPetal.MedJM.Columns
