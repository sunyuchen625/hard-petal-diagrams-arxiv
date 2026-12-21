import AlternatingRows

namespace HardPetal.MedJM
open Chords Block Omega Shield
variable {p q : Word} {N : ℕ}

namespace Alternating
variable {d : ℕ} {e f : Edge}

def Pivot (d z : ℕ) (e : Edge) : Prop :=
  (min e.1 e.2 = 0 ∧ max e.1 e.2 = d) ∨
  (min e.1 e.2 = 0 ∧ max e.1 e.2 = d+1) ∨
  (z=0 ∧ min e.1 e.2 = 1 ∧ max e.1 e.2 = d+1)

theorem misses (v : IsPetalWord q) (m : e∈pairsAtZero q) :
    e.1 ≠ q[0]! ∧ e.2 ≠ q[0]! := by
  cases q with
  | nil => contradiction
  | cons z l =>
    have nd := (List.nodup_cons.mp v.nodup).1
    obtain ⟨a,b⟩ := mem_pairsAdj_mem' l e.1 e.2 m
    change e.1≠z ∧ e.2≠z
    exact ⟨fun h => nd (h ▸ a),fun h => nd (h ▸ b)⟩

theorem aligned (h : Alternating p d) (g : CyclicEq p q) (m : e∈pairsAtZero q) :
    Link d (min e.1 e.2) (max e.1 e.2) := by
  rcases near_pair g (show joins (pairsAtZero q) e.1 e.2 from .inl m) with a|a
  · exact h.links a
  · rw [min_comm,max_comm]
    exact h.links a

theorem pivot (h : Alternating p d) (g : CyclicEq p q) :
    ∃ e∈pairsAtZero q, Pivot d q[0]! e := by
  have v := cut_petal h.valid g
  have n := h.size
  have z := h.count
  have l := cyclicEq_length g
  by_cases t : 0=q[0]!
  · obtain ⟨u,m⟩ := Referee.partnerExists v (z:=d+1) (by omega) (by omega)
    rcases m with m|m
    · refine ⟨_,m,?_⟩
      have a := h.aligned g m
      have b := misses v m
      simp only [Link,Pivot] at a b ⊢
      omega
    · refine ⟨_,m,?_⟩
      have a := h.aligned g m
      have b := misses v m
      simp only [Link,Pivot] at a b ⊢
      omega
  · obtain ⟨u,m⟩ := Referee.partnerExists v (by omega) t
    rcases m with m|m
    · refine ⟨_,m,?_⟩
      have a := h.aligned g m
      simp only [Link,Pivot] at a ⊢
      omega
    · refine ⟨_,m,?_⟩
      have a := h.aligned g m
      simp only [Link,Pivot] at a ⊢
      omega

end Alternating

end HardPetal.MedJM
