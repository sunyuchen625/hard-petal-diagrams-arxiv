import HardPetal.OmegaMatching
import HardPetal.OmegaWords

namespace HardPetal.Omega

theorem distinguished_candidate {N r m w : Nat} {e f : Nat × Nat}
    (hr : r < N) (ha : e.1 < N) (hb : e.2 < N) (hc : f.1 < N) (hd : f.2 < N)
    (h : Distinguished N r m w e f) : Candidate N e f := by
  have link {x y : Nat} (hx : x < N) (hy : y < N) (t : Nat)
      (h₁ : spin N r x = t) (h₂ : spin N r y = t+1) : Suc N x y :=
    spin_suc_of_unit hr hx hy (by rw [h₁, h₂])
  simp only [Distinguished, samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> rcases h with ⟨h₁ | h₁,h₂ | h₂⟩ <;>
    obtain ⟨_,_⟩ := h₁ <;> obtain ⟨_,_⟩ := h₂ <;>
    simp only [Candidate] <;> solve
      | left; constructor <;> apply link <;> assumption
      | right; left; constructor <;> apply link <;> assumption
      | right; right; left; constructor <;> apply link <;> assumption
      | right; right; right; constructor <;> apply link <;> assumption

-- Once both edge types are fixed, the cyclic shifts and the table rows
-- are Presburger conditions. Most pairs can be excluded in both directions.
local macro "compare_shifts" row:ident : tactic => `(tactic| first
  | exact False.elim (by omega)
  | exact iff_of_false
      (by rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;>
          unfold Suc at h₁ h₂ <;> omega)
      (by unfold $row; omega)
  | unfold $row; simp +arith [Candidate, Suc] <;> omega)

private theorem plus_edge_no_gap {k j a b : Nat} (hk : 3 ≤ k)
    (e : PlusEdgeCase k j a b) : ¬ Suc (4*k+1) a b ∧ ¬ Suc (4*k+1) b a := by
  cases e <;> unfold Suc <;> omega

set_option maxHeartbeats 10000000 in
private theorem plus_edge_classification {k u v a b c d : Nat}
    (hk : 3 ≤ k) (huv : u < v) (e : PlusEdgeCase k u a b)
    (f : PlusEdgeCase k v c d) :
    Candidate (4*k+1) (a,b) (c,d) ↔ PlusRow k u v := by
  cases e <;> (as_aux_lemma => cases f <;> compare_shifts PlusRow)

theorem plus_no_gap {k j : Nat} (hk : 3 ≤ k) (hj : j < 4*k+1) :
    ¬ Suc (4*k+1) (plusEdge k j).1 (plusEdge k j).2 ∧
    ¬ Suc (4*k+1) (plusEdge k j).2 (plusEdge k j).1 :=
  plus_edge_no_gap hk (plusEdge_cases hk hj)

theorem plus_candidates {k u v : Nat} (hk : 3 ≤ k) (huv : u < v) (hv : v < 4*k+1) :
    Candidate (4*k+1) (plusEdge k u) (plusEdge k v) ↔ PlusRow k u v :=
  plus_edge_classification hk huv (plusEdge_cases hk (Nat.lt_trans huv hv))
    (plusEdge_cases hk hv)

private theorem minus_edge_no_gap {k j a b : Nat} (hk : 5 ≤ k)
    (e : MinusEdgeCase k j a b) : ¬ Suc (4*k-1) a b ∧ ¬ Suc (4*k-1) b a := by
  cases e <;> unfold Suc <;> omega

set_option maxHeartbeats 10000000 in
private theorem minus_edge_classification {k u v a b c d : Nat}
    (hk : 5 ≤ k) (huv : u < v) (e : MinusEdgeCase k u a b)
    (f : MinusEdgeCase k v c d) :
    Candidate (4*k-1) (a,b) (c,d) ↔ MinusRow k u v := by
  cases e <;> (as_aux_lemma => cases f <;> compare_shifts MinusRow)

theorem minus_no_gap {k j : Nat} (hk : 5 ≤ k) (hj : j < 4*k-1) :
    ¬ Suc (4*k-1) (minusEdge k j).1 (minusEdge k j).2 ∧
    ¬ Suc (4*k-1) (minusEdge k j).2 (minusEdge k j).1 :=
  minus_edge_no_gap hk (minusEdge_cases hk hj)

theorem minus_candidates {k u v : Nat} (hk : 5 ≤ k) (huv : u < v) (hv : v < 4*k-1) :
    Candidate (4*k-1) (minusEdge k u) (minusEdge k v) ↔ MinusRow k u v :=
  minus_edge_classification hk huv (minusEdge_cases hk (Nat.lt_trans huv hv))
    (minusEdge_cases hk hv)

/-- An ordered pair of disjoint index edges with the opposite unit shifts.
The last index and index zero are consecutive on the index circle. -/
def CandidateAt (N : Nat) (edge : Nat → Nat × Nat) (u v : Nat) : Prop :=
  u+1 < v ∧ v < N ∧ (0 < u ∨ v+1 < N) ∧ Candidate N (edge u) (edge v)

/-- Table 1, first block. The guards use addition so that empty ranges
at k = 3 and k = 4 retain their usual integer interpretation. -/
theorem plus_table_one {k u v : Nat} (hk : 3 ≤ k) :
    CandidateAt (4*k+1) (plusEdge k) u v ↔
      (u = 2*k-3 ∧ v = 4*k-3) ∨
      (u = 2*k-5 ∧ v = 4*k-6) ∨
      (∃ i, i+4 ≤ k ∧ u = 2*i+1 ∧ v = 2*k+2*i) ∨
      (∃ i, i+5 ≤ k ∧ u = 2*i+1 ∧ v = 2*k+2*i+2) ∨
      (4 ≤ k ∧ u = 2*k ∧ v = 4*k) := by
  have rows : CandidateAt (4*k+1) (plusEdge k) u v ↔ PlusRow k u v := by
    constructor
    · rintro ⟨huv,hv,_,h⟩
      exact (plus_candidates hk (by omega) hv).mp h
    · intro h
      obtain ⟨hu,huv,hv⟩ := h.separated hk
      exact ⟨huv,hv,.inl hu,(plus_candidates hk (by omega) hv).mpr h⟩
  rw [rows]
  constructor
  · rintro (h | h | ⟨hp,_,hi,hv⟩ | ⟨hp,_,hi,hv⟩ | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨u/2, by omega, by omega, by omega⟩))
    · exact .inr (.inr (.inr (.inl ⟨u/2, by omega, by omega, by omega⟩)))
    · exact .inr (.inr (.inr (.inr h)))
  · rintro (h | h | ⟨i,hi,hu,hv⟩ | ⟨i,hi,hu,hv⟩ | h) <;> unfold PlusRow <;> omega

/-- Table 1, second block, including the closing edge at i = k - 4. -/
theorem minus_table_one {k u v : Nat} (hk : 5 ≤ k) :
    CandidateAt (4*k-1) (minusEdge k) u v ↔
      (u = 2*k-3 ∧ v = 2*k+3) ∨
      (∃ i, i+4 ≤ k ∧ u = 2*i+2 ∧ v = 2*k+6+2*i) ∨
      (∃ i, 1 ≤ i ∧ i+4 ≤ k ∧ u = 2*i+2 ∧ v = 2*k+4+2*i) := by
  have rows : CandidateAt (4*k-1) (minusEdge k) u v ↔ MinusRow k u v := by
    constructor
    · rintro ⟨huv,hv,_,h⟩
      exact (minus_candidates hk (by omega) hv).mp h
    · intro h
      obtain ⟨hu,huv,hv⟩ := h.separated hk
      exact ⟨huv,hv,.inl hu,(minus_candidates hk (by omega) hv).mpr h⟩
  rw [rows]
  constructor
  · rintro (h | ⟨hp,hu,hi,hv⟩ | ⟨hp,hu,hi,hv⟩)
    · exact .inl h
    · exact .inr (.inl ⟨(u-2)/2, by omega, by omega, by omega⟩)
    · exact .inr (.inr ⟨(u-2)/2, by omega, by omega, by omega, by omega⟩)
  · rintro (h | ⟨i,hi,hu,hv⟩ | ⟨i,hi₁,hi₂,hu,hv⟩) <;> unfold MinusRow <;> omega

end HardPetal.Omega
