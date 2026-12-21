import PrintedTables
import Residues

namespace HardPetal.MedJM.Columns
open Omega
variable {k j a b r t u v ℓ d : ℕ}
set_option maxHeartbeats 5000000

private theorem fields (hk : 3≤k) (x : EdgesPlus k j a b r) :
    j<4*k+1 ∧ PlusEdgeCase k j a b ∧ r=plusResidue k j := by
  refine ⟨?_,?_,?_⟩
  · cases x <;> omega
  · cases x
    · exact .row0
    · exact (.row1 ‹_›)
    · exact (.row2 ‹_›)
    · exact (.row3 ‹_›)
    · exact .row4
    · exact .row5
    · exact .row6
    · exact .row7
    · exact (.row8 ‹_›)
    · exact (.row9 ‹_›)
    · exact (.row10 ‹_›)
    · exact (.row11 ‹_›)
    · exact (.row12 ‹_›)
    · exact .row13
    · exact .row14
    · exact .row15
    · exact .row16
    · exact .row17
    · exact .row18
    · exact .row19
  · cases x <;> (as_aux_lemma =>
      unfold plusResidue
      simp (disch := first | trivial | omega) only [↓ite_eq_left, ↓ite_eq_right])

private theorem include_row (hk : 3≤k) (x : PlusEdgeCase k j a b) :
    EdgesPlus k j a b (plusResidue k j) := by
  cases x <;> unfold plusResidue <;>
    simp (disch := first | trivial | omega) only [↓ite_eq_left, ↓ite_eq_right]
  · exact .row0
  · exact (.row1 ‹_›)
  · exact (.row2 ‹_›)
  · exact (.row3 ‹_›)
  · exact .row4
  · exact .row5
  · exact .row6
  · exact .row7
  · exact (.row8 ‹_›)
  · exact (.row9 ‹_›)
  · exact (.row10 ‹_›)
  · exact (.row11 ‹_›)
  · exact (.row12 ‹_›)
  · exact .row13
  · exact .row14
  · exact .row15
  · exact .row16
  · exact .row17
  · exact .row18
  · exact .row19

/-- Both directions, including every endpoint of the printed ranges. -/
theorem plus_table (hk : 3≤k) :
    EdgesPlus k j a b r ↔ j<4*k+1 ∧ plusEdge k j=(a,b) ∧ (a+b)%(4*k+1)=r := by
  constructor
  · intro e
    obtain ⟨l,c,t⟩ := fields hk e
    have d := plus_edge_value hk c
    have w := plus_edge_sum hk l
    rw [d] at w
    exact ⟨l,d,w.trans t.symm⟩
  rintro ⟨l,g,rfl⟩
  have t := include_row hk (plusEdge_cases hk l)
  rw [←plus_edge_sum hk l,g] at t
  exact t

end HardPetal.MedJM.Columns
