import AlternatingPivot

namespace HardPetal.MedJM
open Chords Block Omega Shield
variable {p q : Word} {N : ℕ}

namespace Alternating
variable {d : ℕ} {e f : Edge}

theorem crossing (h : Alternating p d) (g : CyclicEq p q) (i : e∈pairsAtZero q)
    (j : f∈pairsAtZero q) (b : Pivot d q[0]! e) (n : e≠f) :
    ¬inside e f ∧ ¬inside f e := by
  have v := cut_petal h.valid g
  have l := h.aligned g j
  have u := misses v j
  have t := disjoint_word v _ i _ j n
  have := h.count
  simp only [Chords.inside,side,decide_eq_decide,Link,apart,Pivot] at l t b ⊢
  rcases b with b|b|b <;> omega

private theorem spare (a b c : ℕ) : ∃ t, t<4 ∧ t≠a ∧ t≠b ∧ t≠c := by
  by_cases u : 0≠a ∧ 0≠b ∧ 0≠c
  · exact ⟨0,by decide,u⟩
  by_cases v : 1≠a ∧ 1≠b ∧ 1≠c
  · exact ⟨1,by decide,v⟩
  by_cases w : 2≠a ∧ 2≠b ∧ 2≠c
  · exact ⟨2,by decide,w⟩
  exact ⟨3,by omega⟩

theorem no_isolated (h : Alternating p d) : ¬someChord p := by
  rintro ⟨q,c,a,b,i,t⟩
  obtain ⟨e,j,r⟩ := h.pivot c
  by_cases n : e=(a,b)
  · subst e
    have l := cyclicEq_length c
    have s := h.size
    have z := h.count
    obtain ⟨k,u,x,y,w⟩ := spare a b q[0]!
    obtain ⟨v,m⟩ := Referee.partnerExists (cut_petal h.valid c) (by omega) w
    rcases m with m|m
    · exact (h.crossing c j m r (by simp [Ne.symm x])).1 (t _ m)
    · exact (h.crossing c j m r (by simp [Ne.symm y])).1 (t _ m)
  exact (h.crossing c j i r n).2 (t _ j)

theorem no_bad (h : Alternating p d) : 1∉tests p :=
  fun t => h.no_isolated ((tests_iff h.valid.1).mp t)

end Alternating

end HardPetal.MedJM
