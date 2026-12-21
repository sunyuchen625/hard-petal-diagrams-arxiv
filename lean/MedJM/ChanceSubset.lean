import ChanceJoint

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {x y z : H m} {s t : Finset (H m)} {p : P m}

def Match (p : P m) (z x y : H m) := pairedPos (p z) (p x) (p y)
def Closed (p : P m) (z : H m) (s : Finset (H m)) :=
  ∀ i j, Match p z i j → (i∈s ↔ j∈s)
def isolate (x y z : H m) (s : Finset (H m)) (p : P m) :=
  Match p z x y ∧ Closed p z s
def others (x y z : H m) : Finset (H m) := ({x,y,z} : Finset (H m))ᶜ

theorem mate_flip (v : Match p z x y) : Match p z y x := by
  obtain ⟨i,d,k,f⟩ := v
  exact ⟨i,!d,f,by simpa⟩

theorem mate_ne (v : Match p z x y) : x≠y ∧ z≠x ∧ z≠y := by
  have t {a b : H m} (k : Match p z a b) : z≠a := by
    rintro rfl
    obtain ⟨i,d,e,_⟩ := k
    have := (positions _).injective (e.trans (base _).symm)
    contradiction
  exact ⟨by rintro rfl;exact no_near _ (pair_near v),t v,t (mate_flip v)⟩

theorem mate_any (p : P m) {z i : H m} (e : i≠z) : ∃ j, Match p z i j := by
  obtain ⟨k,h⟩ := (positions (p z)).surjective (p i)
  rcases k with _|⟨t,d⟩
  · rw [base] at h;exact (e (p.injective h.symm)).elim
  exact ⟨_,t,d,h,(p.apply_symm_apply _).symm⟩

theorem map_set (s t : Finset (H m)) (h : s.card=t.card) :
    ∃ r : P m, (∀ i, i∈s ↔ r i∈t) ∧ ∀ i, i∉s → i∉t → r i=i := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have u : t=∅ := card_eq_zero.mp h.symm
    exact ⟨Equiv.refl _,by simp [u]⟩
  | @insert x s w ih =>
    rw [card_insert_of_notMem w] at h
    obtain ⟨y,g⟩ := card_pos.mp (show 0<t.card by omega)
    obtain ⟨r,j,k⟩ := ih (t.erase y) (by rw [card_erase_of_mem g];omega)
    have a : r x∉t.erase y := mt (j _).mpr w
    refine ⟨r.trans (Equiv.swap (r x) y),?_,?_⟩
    · intro i
      rw [mem_insert,Equiv.trans_apply]
      by_cases u : i=x
      · simp [u,g]
      have v := r.injective.ne u
      by_cases b : r i=y
      · rw [b,Equiv.swap_apply_right]
        have l : i∉s := by rw [j,b];simp
        have q : r x∉t := fun c => a (mem_erase.mpr ⟨by rw [←b];exact v.symm,c⟩)
        simp [u,l,q]
      rw [Equiv.swap_apply_of_ne_of_ne v b]
      simp [u,j,mem_erase,b]
    · intro i u v
      simp only [mem_insert,not_or] at u
      have e := k i u.2 (fun a => v (mem_of_mem_erase a))
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (r.injective.ne u.1)
        (show r i≠y by rw [e];rintro rfl;contradiction),e]

theorem same_chance (a : s ⊆ others x y z) (b : t ⊆ others x y z) (h : s.card=t.card) :
    Pr (isolate x y z s)=Pr (isolate x y z t) := by
  obtain ⟨r,f,g⟩ := map_set s t h
  have j (i) (k : i∈({x,y,z} : Finset (H m))) : r i=i :=
    g _ (fun w => mem_compl.mp (a w) k) (fun w => mem_compl.mp (b w) k)
  let e := Equiv.equivCongr r (Equiv.refl (H m))
  have act (p : P m) (i) : e p (r i)=p i := by simp [e]
  have fixed (p : P m) (i) (k : i∈({x,y,z} : Finset (H m))) : e p i=p i :=
    by simpa only [j i k] using act p i
  unfold Pr mean avg
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro p
  have mated (i l) : Match (e p) z (r i) (r l) ↔ Match p z i l := by
    rw [Match,Match,act,act,fixed p z (by simp)]
  have k : Closed p z s ↔ Closed (e p) z t := by
    constructor
    · intro u i l v
      obtain ⟨i,rfl⟩ := r.surjective i
      obtain ⟨l,rfl⟩ := r.surjective l
      rw [←f,←f]
      exact u i l ((mated _ _).mp v)
    · intro u i l v
      rw [f,f]
      exact u _ _ ((mated _ _).mpr v)
  simp only [isolate,k,Match,fixed p x (by simp),fixed p y (by simp),fixed p z (by simp)]

end
end PetalProbability.Chance
