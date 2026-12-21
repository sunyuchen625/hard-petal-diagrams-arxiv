import ChanceBridge

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Shield MedJM PetalumaBridge
variable {p q : P m} {x y z i j : H m} {w : Word}

theorem count_zero (p : P m) (b : Bool) : W b p=0 ↔ ∀ x, ¬event (b,x) p := by
  rw [W,cnt,card_eq_zero]
  simp [filter_eq_empty_iff,hit]

theorem count_one_iff (p : P m) (b : Bool) :
    W b p≤1 ↔ ∀ ⦃x y : H m⦄, event (b,x) p → event (b,y) p → x=y := by
  rw [W,cnt,card_le_one]
  simp only [mem_filter,mem_univ,true_and,hit]
  exact ⟨fun h _ _ a b => h _ a _ b,fun h _ a _ b => h a b⟩

theorem gap_free (p : P m) : gapFree p.symm ↔ X p=0 := by
  rw [count_zero]
  constructor
  · intro h x t
    change near (p x) (p (x+1)) at t
    rcases t with e|e
    · have k := (h (p x)).1
      rw [←e,p.symm_apply_apply,p.symm_apply_apply] at k;contradiction
    have k := (h (p (x+1))).2
    rw [←e,p.symm_apply_apply,p.symm_apply_apply] at k;contradiction
  intro h i
  constructor
  · intro v
    apply h (p.symm i)
    change near (p (p.symm i)) (p (p.symm i+1))
    rw [←v,p.apply_symm_apply,p.apply_symm_apply]
    exact Or.inl rfl
  intro v
  apply h (p.symm (i+1))
  change near (p (p.symm (i+1))) (p (p.symm (i+1)+1))
  rw [←v,p.apply_symm_apply,p.apply_symm_apply]
  exact Or.inr rfl

theorem short_U (h : event (U x) p) : ∃ z, blank p x (x+1) z := by
  have g {i j : H m} (e : p j=p i+1) : ∃ z, Match p z i j := by
    let b := p i-1
    have t : pairedPos b (p i) (p j) := by
      refine ⟨⟨0,by omega⟩,false,?_,?_⟩
      · rw [positions_pair];change p i-1+1=p i;exact sub_add_cancel _ _
      rw [positions_pair,e]
      change p i-1+(1+1)=p i+1
      rw [←add_assoc,sub_add_cancel]
    exact ⟨p.symm b,by rw [Match,p.apply_symm_apply];exact t⟩
  have t : ∃ z, Match p z x (x+1) := by
    rcases (show near (p x) (p (x+1)) from h) with v|v
    · exact g v
    obtain ⟨z,q⟩ := g v
    exact ⟨z,mate_flip q⟩
  obtain ⟨z,q⟩ := t
  have u : arc x (x+1)=∅ := card_eq_zero.mp (unit_arc _)
  exact ⟨z,blank_iff.mpr ⟨q,fun _ _ _ => by simp [u]⟩⟩

theorem short_enough (a : ¬stray p) (b : X p=0) (t : blank p x y z) :
    (event (V x) p ∧ y=x+1+1) ∨ (event (V y) p ∧ x=y+1+1) := by
  have w {i j : H m} (d : gap i j≤m+1) (v : blank p i j z) :
      event (V i) p ∧ j=i+1+1 := by
    have k : gap i j≤1 := by
      by_contra! g
      exact a ⟨i,j,z,g,d,blank_iff.mp v⟩
    obtain ⟨⟨c,u⟩,rfl,rfl,e⟩ := tiny v k
    cases c
    · exact ((count_zero p false).mp b u e).elim
    exact ⟨e,rfl⟩
  exact (short_arc (mate_ne t.1).1).imp (fun d => w d t) (fun d => w d (reverse t))

theorem compare_none (a : ¬stray p) : 1∉tests (toWord p.symm) ↔ empty p := by
  rw [locked_iff,empty,count_zero,count_zero]
  constructor
  · intro g
    constructor
    · intro x h
      obtain ⟨z,t⟩ := short_U h
      simpa using g x _ z t
    intro x h
    simpa using g x _ _ (short_V h)
  rintro ⟨u,v⟩ x y z t
  rcases short_enough a ((count_zero p false).mpr u) t with k|k
  · exact (v x k.1).elim
  exact (v y k.1).elim

end
end PetalProbability.Chance
