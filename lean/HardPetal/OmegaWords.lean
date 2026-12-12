import HardPetal.Basic
import HardPetal.OmegaTable

namespace HardPetal.Omega

/-- The entries of the two words in the unknot construction, indexed from zero.
The alternating formulas give the pairs in the long blocks. -/
def plusHeight (k j : Nat) : Nat :=
  if j = 0 then 0
  else if j ≤ 2*k-5 then if j%2 = 1 then 10+j else 4*k+1-j
  else if j = 2*k-4 then 1
  else if j = 2*k-3 then 7
  else if j = 2*k-2 then 4
  else if j = 2*k-1 then 6
  else if j < 4*k-6 then if j%2 = 0 then 6*k-j else j+9-2*k
  else if j = 4*k-6 then 2*k+4
  else if j = 4*k-5 then 2
  else if j = 4*k-4 then 5
  else if j = 4*k-3 then 3
  else if j = 4*k-2 then 8
  else if j = 4*k-1 then 2*k+6
  else 9

def minusHeight (k j : Nat) : Nat :=
  if j = 0 then 0
  else if j ≤ 2*k-5 then if j%2 = 1 then 2*k+5-j else 2*k+4+j
  else if j = 2*k-4 then 1
  else if j = 2*k-3 then 7
  else if j = 2*k-2 then 4
  else if j = 2*k-1 then 6
  else if j = 2*k then 2*k+5
  else if j = 2*k+1 then 2
  else if j = 2*k+2 then 5
  else if j = 2*k+3 then 3
  else if j = 2*k+4 then 8
  else if j = 2*k+5 then 2*k+3
  else if j%2 = 0 then 4*k+7-j else j

def plusWord (k : Nat) : Word := (List.range (4*k+1)).map (plusHeight k)
def minusWord (k : Nat) : Word := (List.range (4*k-1)).map (minusHeight k)

abbrev plusEdge (k : Nat) := wordEdge (4*k+1) (plusHeight k)
abbrev minusEdge (k : Nat) := wordEdge (4*k-1) (minusHeight k)

/-- Ordered cyclic edges in the plus branch of the edge-sum table. -/
inductive PlusEdgeCase (k : Nat) : Nat → Nat → Nat → Prop where
  | row0 : PlusEdgeCase k (0) (0) (11)
  | row1 {i : Nat} (h : i+4 ≤ k) : PlusEdgeCase k (2*i+1) (11+2*i) (4*k-1-2*i)
  | row2 {i : Nat} (h : i+5 ≤ k) : PlusEdgeCase k (2*i+2) (4*k-1-2*i) (13+2*i)
  | row3 (h : 4 ≤ k) : PlusEdgeCase k (2*k-6) (2*k+7) (2*k+5)
  | row4 : PlusEdgeCase k (2*k-5) (2*k+5) (1)
  | row5 : PlusEdgeCase k (2*k-4) (1) (7)
  | row6 : PlusEdgeCase k (2*k-3) (7) (4)
  | row7 : PlusEdgeCase k (2*k-2) (4) (6)
  | row8 (h : 4 ≤ k) : PlusEdgeCase k (2*k-1) (6) (4*k)
  | row9 (h : k = 3) : PlusEdgeCase k (2*k-1) (6) (10)
  | row10 {i : Nat} (h : i+4 ≤ k) : PlusEdgeCase k (2*k+2*i) (4*k-2*i) (10+2*i)
  | row11 {i : Nat} (h : i+5 ≤ k) : PlusEdgeCase k (2*k+2*i+1) (10+2*i) (4*k-2-2*i)
  | row12 (h : 4 ≤ k) : PlusEdgeCase k (4*k-7) (2*k+2) (2*k+4)
  | row13 : PlusEdgeCase k (4*k-6) (2*k+4) (2)
  | row14 : PlusEdgeCase k (4*k-5) (2) (5)
  | row15 : PlusEdgeCase k (4*k-4) (5) (3)
  | row16 : PlusEdgeCase k (4*k-3) (3) (8)
  | row17 : PlusEdgeCase k (4*k-2) (8) (2*k+6)
  | row18 : PlusEdgeCase k (4*k-1) (2*k+6) (9)
  | row19 : PlusEdgeCase k (4*k) (9) (0)

/-- Ordered cyclic edges in the minus branch of the edge-sum table. -/
inductive MinusEdgeCase (k : Nat) : Nat → Nat → Nat → Prop where
  | row0 : MinusEdgeCase k (0) (0) (2*k+4)
  | row1 {i : Nat} (h : i+4 ≤ k) : MinusEdgeCase k (2*i+1) (2*k+4-2*i) (2*k+6+2*i)
  | row2 {i : Nat} (h : i+4 ≤ k) : MinusEdgeCase k (2*i+2) (2*k+6+2*i) (2*k+2-2*i)
  | row3 : MinusEdgeCase k (2*k-5) (10) (1)
  | row4 : MinusEdgeCase k (2*k-4) (1) (7)
  | row5 : MinusEdgeCase k (2*k-3) (7) (4)
  | row6 : MinusEdgeCase k (2*k-2) (4) (6)
  | row7 : MinusEdgeCase k (2*k-1) (6) (2*k+5)
  | row8 : MinusEdgeCase k (2*k) (2*k+5) (2)
  | row9 : MinusEdgeCase k (2*k+1) (2) (5)
  | row10 : MinusEdgeCase k (2*k+2) (5) (3)
  | row11 : MinusEdgeCase k (2*k+3) (3) (8)
  | row12 : MinusEdgeCase k (2*k+4) (8) (2*k+3)
  | row13 : MinusEdgeCase k (2*k+5) (2*k+3) (2*k+1)
  | row14 {i : Nat} (h : i+5 ≤ k) : MinusEdgeCase k (2*k+6+2*i) (2*k+1-2*i) (2*k+7+2*i)
  | row15 {i : Nat} (h : i+5 ≤ k) : MinusEdgeCase k (2*k+7+2*i) (2*k+7+2*i) (2*k-1-2*i)
  | row16 : MinusEdgeCase k (4*k-2) (9) (0)

-- Evaluate each index cut before descending into its two branches.
local macro "resolveCuts" : tactic => `(tactic|
  simp (disch := first | trivial | omega) only [↓ite_eq_left, ↓ite_eq_right, ite_true, ite_false])

set_option maxHeartbeats 5000000 in
theorem plus_edge_value {k j a b : Nat} (hk : 3 ≤ k)
    (h : PlusEdgeCase k j a b) : plusEdge k j = (a,b) := by
  cases h <;> (as_aux_lemma =>
    unfold plusEdge wordEdge
    resolveCuts
    apply Prod.ext <;> dsimp only <;> unfold plusHeight
    all_goals resolveCuts <;> omega)


theorem plusEdge_cases {k j : Nat} (hk : 3 ≤ k) (hj : j < 4*k+1) :
    PlusEdgeCase k j (plusEdge k j).1 (plusEdge k j).2 := by
  have atIndex {i a b : Nat} (hc : PlusEdgeCase k i a b) (he : j = i) :
      PlusEdgeCase k j (plusEdge k j).1 (plusEdge k j).2 := by
    subst i
    rw [plus_edge_value hk hc]
    exact hc
  by_cases hrow0 : j = 0
  · exact atIndex (.row0) hrow0
  by_cases band1 : j < 2*k-6
  · by_cases odd : j%2 = 1
    · exact atIndex (.row1 (i := j/2) (by omega)) (by omega)
    · exact atIndex (.row2 (i := (j-2)/2) (by omega)) (by omega)
  by_cases hrow3 : j = 2*k-6
  · exact atIndex (.row3 (by omega)) hrow3
  by_cases hrow4 : j = 2*k-5
  · exact atIndex (.row4) hrow4
  by_cases hrow5 : j = 2*k-4
  · exact atIndex (.row5) hrow5
  by_cases hrow6 : j = 2*k-3
  · exact atIndex (.row6) hrow6
  by_cases hrow7 : j = 2*k-2
  · exact atIndex (.row7) hrow7
  by_cases h8 : j = 2*k-1
  · by_cases small : k = 3
    · exact atIndex (.row9 small) h8
    · exact atIndex (.row8 (by omega)) h8
  by_cases band10 : j < 4*k-7
  · by_cases odd : j%2 = 0
    · exact atIndex (.row10 (i := (j-2*k)/2) (by omega)) (by omega)
    · exact atIndex (.row11 (i := (j-2*k)/2) (by omega)) (by omega)
  by_cases hrow12 : j = 4*k-7
  · exact atIndex (.row12 (by omega)) hrow12
  by_cases hrow13 : j = 4*k-6
  · exact atIndex (.row13) hrow13
  by_cases hrow14 : j = 4*k-5
  · exact atIndex (.row14) hrow14
  by_cases hrow15 : j = 4*k-4
  · exact atIndex (.row15) hrow15
  by_cases hrow16 : j = 4*k-3
  · exact atIndex (.row16) hrow16
  by_cases hrow17 : j = 4*k-2
  · exact atIndex (.row17) hrow17
  by_cases hrow18 : j = 4*k-1
  · exact atIndex (.row18) hrow18
  exact atIndex .row19 (by omega)

set_option maxHeartbeats 5000000 in
theorem minus_edge_value {k j a b : Nat} (hk : 5 ≤ k)
    (h : MinusEdgeCase k j a b) : minusEdge k j = (a,b) := by
  cases h <;> (as_aux_lemma =>
    unfold minusEdge wordEdge
    resolveCuts
    apply Prod.ext <;> dsimp only <;> unfold minusHeight
    all_goals resolveCuts <;> omega)


theorem minusEdge_cases {k j : Nat} (hk : 5 ≤ k) (hj : j < 4*k-1) :
    MinusEdgeCase k j (minusEdge k j).1 (minusEdge k j).2 := by
  have atIndex {i a b : Nat} (hc : MinusEdgeCase k i a b) (he : j = i) :
      MinusEdgeCase k j (minusEdge k j).1 (minusEdge k j).2 := by
    subst i
    rw [minus_edge_value hk hc]
    exact hc
  by_cases hrow0 : j = 0
  · exact atIndex (.row0) hrow0
  by_cases band1 : j < 2*k-5
  · by_cases odd : j%2 = 1
    · exact atIndex (.row1 (i := j/2) (by omega)) (by omega)
    · exact atIndex (.row2 (i := (j-2)/2) (by omega)) (by omega)
  by_cases hrow3 : j = 2*k-5
  · exact atIndex (.row3) hrow3
  by_cases hrow4 : j = 2*k-4
  · exact atIndex (.row4) hrow4
  by_cases hrow5 : j = 2*k-3
  · exact atIndex (.row5) hrow5
  by_cases hrow6 : j = 2*k-2
  · exact atIndex (.row6) hrow6
  by_cases hrow7 : j = 2*k-1
  · exact atIndex (.row7) hrow7
  by_cases hrow8 : j = 2*k
  · exact atIndex (.row8) hrow8
  by_cases hrow9 : j = 2*k+1
  · exact atIndex (.row9) hrow9
  by_cases hrow10 : j = 2*k+2
  · exact atIndex (.row10) hrow10
  by_cases hrow11 : j = 2*k+3
  · exact atIndex (.row11) hrow11
  by_cases hrow12 : j = 2*k+4
  · exact atIndex (.row12) hrow12
  by_cases hrow13 : j = 2*k+5
  · exact atIndex (.row13) hrow13
  by_cases wrap : j = 4*k-2
  · exact atIndex .row16 wrap
  by_cases even : j%2 = 0
  · exact atIndex (.row14 (i := (j-(2*k+6))/2) (by omega)) (by omega)
  · exact atIndex (.row15 (i := (j-(2*k+6))/2) (by omega)) (by omega)

private theorem indexedWord_valid {N : Nat} {f : Nat → Nat} (ho : N%2 = 1)
    (hb : ∀ j, j < N → f j < N)
    (hi : ∀ i j, i < N → j < N → f i = f j → i = j) :
    IsPetalWord ((List.range N).map f) := by
  apply IsPetalWord.of_nodup_lt
  · simpa using ho
  · simp only [List.length_map, List.length_range]; omega
  · exact nodup_map_lt_gen N _ List.nodup_range (fun _ h => List.mem_range.mp h) f hi
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    simpa using hb j (List.mem_range.mp hj)

theorem plusHeight_lt {k j : Nat} (hk : 3 ≤ k) (hj : j < 4*k+1) :
    plusHeight k j < 4*k+1 := by
  have bounded {i a b : Nat} (h : PlusEdgeCase k i a b) : a < 4*k+1 := by
    cases h <;> omega
  exact bounded (plusEdge_cases hk hj)

set_option maxHeartbeats 3000000 in
theorem plusWord_valid {k : Nat} (hk : 3 ≤ k) : IsPetalWord (plusWord k) := by
  apply indexedWord_valid (by omega) (fun _ => plusHeight_lt hk)
  have uniqueIndex {i j a b c d : Nat} (h : PlusEdgeCase k i a b)
      (h' : PlusEdgeCase k j c d) (he : a = c) : i = j := by
    cases h <;> (as_aux_lemma => cases h' <;> omega)
  intro i j hi hj he
  exact uniqueIndex (plusEdge_cases hk hi) (plusEdge_cases hk hj) he

theorem minusHeight_lt {k j : Nat} (hk : 5 ≤ k) (hj : j < 4*k-1) :
    minusHeight k j < 4*k-1 := by
  have bounded {i a b : Nat} (h : MinusEdgeCase k i a b) : a < 4*k-1 := by
    cases h <;> omega
  exact bounded (minusEdge_cases hk hj)

set_option maxHeartbeats 3000000 in
theorem minusWord_valid {k : Nat} (hk : 5 ≤ k) : IsPetalWord (minusWord k) := by
  apply indexedWord_valid (by omega) (fun _ => minusHeight_lt hk)
  have uniqueIndex {i j a b c d : Nat} (h : MinusEdgeCase k i a b)
      (h' : MinusEdgeCase k j c d) (he : a = c) : i = j := by
    cases h <;> (as_aux_lemma => cases h' <;> omega)
  intro i j hi hj he
  exact uniqueIndex (minusEdge_cases hk hi) (minusEdge_cases hk hj) he

end HardPetal.Omega
