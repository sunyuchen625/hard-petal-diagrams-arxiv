import ChanceMinimum

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Shield MedJM PetalumaBridge
variable {p q : P m} {x y z i j : H m} {w : Word}

theorem one_iff (p : P m) :
    OneCover (toWord p.symm) ↔ ∃ v, ok p v ∧ v.length=1 := by
  constructor
  · rintro ⟨a,t,v⟩
    rw [toWord_length] at t
    exact ⟨[a],⟨by simpa,by simp,v⟩,rfl⟩
  rintro ⟨v,h,t⟩
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp t
  exact ⟨a,by rw [toWord_length];exact h.1 a (by simp),h.2.2⟩

theorem compare_cover (a : ¬stray p) (b : ¬overlap p) :
    gapFree p.symm ∧ OneCover (toWord p.symm) ↔ few p := by
  obtain ⟨e,t⟩ := size_cover a b
  rw [one_iff,gap_free,few]
  constructor
  · rintro ⟨h,v,k,u⟩
    have := t v k
    exact ⟨h,by omega⟩
  rintro ⟨h,k⟩
  obtain ⟨v,l,u⟩ := e
  exact ⟨h,v,l,by omega⟩

theorem cyclic (A : P m → Prop)
    (h : ∀ p : P m, ∀ z : H m, A ((Equiv.addLeft z).trans p) ↔ A p) :
    Events.prob (m:=m) (fun p => A p.val)=Pr (fun p => A p.symm) := by
  rw [Events.prob,cyclic_prob_eq A h]
  have g : Pr A=Pr (fun p => A p.symm) := by
    unfold Pr mean avg
    congr 1
    exact (Equiv.sum_comp (Equiv.symmEquiv (H m) (H m)) (fun p => bit (A p))).symm
  rw [←g,Pr,mean,pr,card_univ]

theorem cut (p : P m) (z : H m) :
    CyclicEq (toWord p) (toWord ((Equiv.addLeft z).trans p)) := by
  refine ⟨z.val,?_⟩
  apply List.ext_getElem
  · simp [toWord_length]
  intro i a b
  have h : i<2*m+5 := by simpa [toWord_length] using b
  rw [rotPos_getElem (by rw [toWord_length];omega),
    toWord_getElem _ (by rw [toWord_length];exact Nat.mod_lt _ (by omega)),
    toWord_getElem _ h]
  simp only [Equiv.trans_apply,Equiv.coe_addLeft,toWord_length]
  congr 2
  apply Fin.ext
  rw [Fin.val_add]
  simp [Nat.add_comm]

theorem no_tests {q : Word} (h : IsPetalWord w) (t : CyclicEq w q) :
    1∉tests w ↔ 1∉tests q := by
  rw [tests_iff h.1,tests_iff (t.isPetalWord h).1]
  apply not_congr
  exact ⟨fun ⟨a,c,e⟩ => ⟨a,cyclicEq_trans (cyclicEq_symm t) c,e⟩,
    fun ⟨a,c,e⟩ => ⟨a,cyclicEq_trans t c,e⟩⟩

theorem one_cut {q : Word} (h : OneCover w) (t : CyclicEq w q) : OneCover q := by
  obtain ⟨i,l,c⟩ := h
  exact ⟨i,by rwa [←cyclicEq_length t],c.cut t⟩

theorem locked_prob (m : ℕ) :
    Events.locked m=Pr (m:=m) (fun p => 1∉tests (toWord p.symm)) :=
  cyclic (fun p => 1∉tests (toWord p)) fun p z => (no_tests (toWord_isPetalWord p) (cut p z)).symm

theorem few_prob (m : ℕ) :
    Events.few m=Pr (m:=m) (fun p => gapFree p.symm ∧ OneCover (toWord p.symm)) := by
  refine cyclic (fun p => gapFree p ∧ OneCover (toWord p)) ?_
  intro p z
  refine and_congr ?_ ⟨fun t => one_cut t (cyclicEq_symm (cut p z)),fun t => one_cut t (cut p z)⟩
  rw [←Switch.count_zero,←Switch.count_zero,Switch.rotate]

end
end PetalProbability.Chance
