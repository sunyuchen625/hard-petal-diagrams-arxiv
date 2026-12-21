import BraidSeed

namespace HardPetal.MedJM.Braided
open Chords Block Omega Shield
variable {p q : Word} {s d k i t N : ℕ}

theorem columns (h : Alternating p d) (a : 2≤k) (b : k≤d) :
    (∀ i, i<2*k-1 → (stabilize k p)[i]! = shift k p[i]!) ∧
    (stabilize k p)[2*k-1]! = 2*d+2 ∧ (stabilize k p)[2*k]! = k ∧
    ∀ i, 2*k - 1 ≤ i → i<2*d+1 → (stabilize k p)[i+2]! = shift k p[i]! := by
  have l := h.size
  have f := grow k p
  have j : ((p.take (2*k-1)).map (shift k)).length=2*k-1 := by
    simp only [List.length_map,List.length_take]; omega
  have m : ((p.take (2*k-1)).map (shift k) ++ [p.length+1,k]).length=2*k+1 := by
    rw [List.length_append,j];simp;omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i e
    rw [getElem!_pos _ _ (by omega),getElem!_pos _ _ (by omega)]
    unfold stabilize
    rw [List.getElem_append_left (by omega),List.getElem_append_left (by omega),
      List.getElem_map,List.getElem_take]
  · rw [getElem!_pos _ _ (by omega)]
    unfold stabilize
    rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
    simp only [j,l,Nat.sub_self];rfl
  · rw [getElem!_pos _ _ (by omega)]
    unfold stabilize
    rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
    simp only [show 2*k-((p.take (2*k-1)).map (shift k)).length=1 by omega];rfl
  intro i e u
  rw [getElem!_pos _ _ (by omega),getElem!_pos _ _ (by omega)]
  unfold stabilize
  rw [List.getElem_append_right (by omega),List.getElem_map,List.getElem_drop]
  congr 2
  omega

theorem step (h : Alternating p d) (a : 2≤k) (b : k≤d) :
    Alternating (stabilize k p) (d+1) := by
  obtain ⟨left,top,m,right⟩ := columns h a b
  refine ⟨valid h b,by omega,by rw [grow,h.size];omega,?_,?_,?_⟩
  · intro i e
    rcases lt_trichotomy i k with v|rfl|v
    · rw [left _ (by omega),h.low _ (by omega),shift,ite_eq_left v]
    · exact m
    rw [show 2*i=2*(i-1)+2 by omega,right _ (by omega) (by omega),
      h.low _ (by omega),shift,ite_eq_right (by omega)]
    omega
  · intro i e
    rcases lt_trichotomy (i+1) k with v|v|v
    · have z := h.high i (by omega)
      rw [left _ (by omega),shift,ite_eq_right (by omega)]
      omega
    · rw [show 2*i+1=2*k-1 by omega,top];omega
    have z := h.high (i-1) (by omega)
    rw [show 2*i+1=2*(i-1)+1+2 by omega,right _ (by omega) (by omega),
      shift,ite_eq_right (by omega)]
    omega
  rw [left 1 (by omega),h.first,shift,ite_eq_right (by omega)]

end HardPetal.MedJM.Braided
