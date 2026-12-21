import ChanceRotation

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Shield MedJM PetalumaBridge
variable {p q : P m} {x y z i j : H m} {w : Word}

theorem coordinates (t : Match p z x y) :
    ∃ i d, x=label p z (i,d) ∧ y=label p z (i,!d) := by
  obtain ⟨i,d,a,b⟩ := t
  exact ⟨i,d,(p.symm_apply_eq.mpr a).symm,(p.symm_apply_eq.mpr b).symm⟩

theorem do_clear {k} (h : blank p (label p z (k,false)) (label p z (k,true)) z) :
    Chords.clear (pairsAtZero (atBase p z))
      ((label p z (k,false)).val,(label p z (k,true)).val) := by
  refine ⟨pairs_word.mpr ⟨k,rfl⟩,?_⟩
  intro e t
  obtain ⟨l,rfl⟩ := pairs_word.mp t
  exact h.2 _ _ (matched p z l false)

theorem from_clear {e : Edge} (h : Chords.clear (pairsAtZero (atBase p z)) e) :
    ∃ x y, e=(x.val,y.val) ∧ blank p x y z := by
  obtain ⟨a,t⟩ := h
  obtain ⟨k,rfl⟩ := pairs_word.mp a
  refine ⟨_,_,rfl,matched p z k false,?_⟩
  intro i j g
  obtain ⟨l,d,rfl,rfl⟩ := coordinates g
  have v := t _ (pairs_word.mpr ⟨l,rfl⟩)
  unfold Chords.inside at v
  cases d
  · exact v
  exact v.symm

def Cover (p : P m) (v : Word) :=
  ∀ x y z, blank p x y z → x.val∈v ∨ y.val∈v

theorem bad_pair {r : Word} {a b : ℕ} (e : CyclicEq (toWord p.symm) (a::b::r))
    (t : oddRuns (side a b) r=1) :
    ∃ z, Chords.clear (pairsAtZero (atBase p z)) (a,b) := by
  obtain ⟨s,u,l,rfl,g,k⟩ := (oneHole_iff _ _).mpr t
  have cut : CyclicEq (a::b::(s++u::l)) (u::(l++a::b::s)) := by
    simpa using swapCut (a::b::s) (u::l)
  obtain ⟨z,v⟩ := recut_full (cyclicEq_trans e cut)
  refine ⟨z,?_⟩
  rw [←v,pairsAtZero,pairsAdj_append_even _ _ k.1,pairsAdj]
  constructor
  · simp
  intro f w
  rcases List.mem_append.mp w with p|q
  · exact k.2 f p
  rcases List.mem_cons.mp q with rfl|r
  · exact inside_self _
  exact g.2 f r

theorem cover_iff (p : P m) (v : Word) : covers (toWord p.symm) v ↔ Cover p v := by
  constructor
  · intro g x y z t
    have read (k : Fin (m+2)) (e : blank p (label p z (k,false)) (label p z (k,true)) z) :=
      meets_cover (toWord_isPetalWord _).1 g (recut p z) (do_clear e)
    obtain ⟨k,d,rfl,rfl⟩ := coordinates t.1
    cases d
    · exact read k t
    exact (read k (reverse t)).symm
  intro g a b r e t
  obtain ⟨z,l⟩ := bad_pair e t
  obtain ⟨x,y,v,h⟩ := from_clear l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
  exact g x y z h

theorem locked_iff (p : P m) : 1∉tests (toWord p.symm) ↔ Cover p [] := by
  rw [←cover_iff]
  refine ⟨?_,cleared⟩
  intro t a b r e h
  obtain ⟨z,v⟩ := bad_pair e h
  exact (t ((tests_iff (toWord_isPetalWord _).1).mpr
    ⟨_,recut p z,(single_iff _).mp ⟨_,v⟩⟩)).elim

end
end PetalProbability.Chance
