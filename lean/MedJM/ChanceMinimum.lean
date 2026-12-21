import ChanceCompare

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Shield MedJM PetalumaBridge
variable {p q : P m} {x y z i j : H m} {w : Word}

theorem hit_count (p : P m) : (hits p).card=X p+Y p := by
  have e : hits p =
      ((univ.filter fun i => event (U i) p).image U) ∪
      ((univ.filter fun i => event (V i) p).image V) := by
    ext ⟨b,i⟩
    cases b <;> simp [hit,U,V]
  have d : Disjoint ((univ.filter fun i => event (U i) p).image U)
      ((univ.filter fun i => event (V i) p).image V) := by
    apply disjoint_left.mpr
    rintro ⟨b,i⟩ u v
    cases b <;> simp [U,V] at u v
  rw [e,card_union_of_disjoint d,card_image_of_injective,card_image_of_injective]
  · simp only [X,Y,W,cnt,hit,U,V]
  · exact fun _ _ k => (Prod.mk.inj k).2
  exact fun _ _ k => (Prod.mk.inj k).2

theorem endpoints (a : Flag m) (h : event a p) : ∃ z, blank p a.2 (tip a) z := by
  obtain ⟨_|_,i⟩ := a
  · exact short_U h
  exact ⟨i+1,short_V h⟩

theorem lower_cover (h : ¬overlap p) (u : Cover p w) : X p+Y p ≤ w.length := by
  have e : ∀ i ∈ hits p, ∃ y∈supp i, y.val ∈ w := by
    intro i t
    obtain ⟨z,k⟩ := endpoints i (hit.mp t)
    rcases u _ _ z k with l|l
    · exact ⟨_,(ends i).2.1,l⟩
    exact ⟨_,(ends i).2.2,l⟩
  choose! f a b using e
  have k : (hits p).card ≤ w.toFinset.card := by
    apply card_le_card_of_injOn (fun i => (f i).val)
    · exact fun i t => List.mem_toFinset.mpr (b i t)
    intro i v j t q
    by_contra g
    have d : j∈crowd (supp i) := mem_filter.mpr ⟨mem_univ _,not_disjoint_iff.mpr
      ⟨f j,a j t,(Fin.ext q) ▸ a i v⟩⟩
    exact h ⟨i,hit.mp v,j,d,Ne.symm g,hit.mp t⟩
  rw [hit_count] at k
  exact k.trans (List.toFinset_card_le _)

def ok (p : P m) (w : Word) :=
  (∀ x∈w, x<2*m+5) ∧ 0<w.length ∧ covers (toWord p.symm) w

theorem upper_cover (h : ¬stray p) :
    ∃ v, ok p v ∧ v.length=max 1 (X p+Y p) := by
  let r := (hits p).toList.map (fun i => i.2.val)
  have k : r.length=X p+Y p := by simp [r,hit_count]
  have t : ∀ x∈r, x<2*m+5 := by
    intro x g
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
    exact i.2.isLt
  have c : Cover p r := by
    have mark {x y z} (e : blank p x y z) (l : gap x y≤m+1) : x.val∈r := by
      have d : gap x y≤1 := by
        by_contra! v
        exact h ⟨_,_,_,v,l,blank_iff.mp e⟩
      obtain ⟨a,u,_,b⟩ := tiny e d
      exact List.mem_map.mpr ⟨a,mem_toList.mpr (hit.mpr b),congrArg Fin.val u⟩
    intro x y z e
    exact (short_arc (mate_ne e.1).1).imp (mark e) (mark (reverse e))
  by_cases b : 0<r.length
  · exact ⟨r,⟨t,b,(cover_iff ..).mpr c⟩,by omega⟩
  have a : r=[] := List.eq_nil_of_length_eq_zero (by omega)
  rw [a] at c
  refine ⟨[0],⟨by simp,by simp,(cover_iff ..).mpr ?_⟩,by simp;omega⟩
  intro x y z e
  simpa using c x y z e

def minimum (p : P m) (n : ℕ) :=
  (∃ v, ok p v ∧ v.length=n) ∧ ∀ w, ok p w → n≤w.length

theorem size_cover (a : ¬stray p) (b : ¬overlap p) :
    minimum p (max 1 (X p+Y p)) := by
  refine ⟨upper_cover a,fun w k => max_le k.2.1 ?_⟩
  exact lower_cover b ((cover_iff p w).mp k.2.2)

end
end PetalProbability.Chance
