import LengthsExpansion

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def word (p : P m) := toWord p.symm
theorem valid (p : P m) : IsPetalWord (word p) := toWord_isPetalWord _
theorem length (p : P m) : (word p).length=2*m+5 := toWord_length _
theorem order (x y : H m) : Omega.Suc (2*m+5) x.val y.val ↔ y=x+1 := by
  rw [←Fin.val_inj,Fin.val_add_one]
  unfold Omega.Suc
  split
  · next h => rw [h,Fin.val_last];simp;omega
  next h =>
    have := mt Fin.ext h
    rw [Fin.val_last] at this
    omega

theorem located {f : ℕ → Bool × Bool}
    (a : ∀ e∈pairsAtZero (atBase p z), f e.1=f e.2)
    (k : Match p z x y) : f x.val=f y.val := by
  obtain ⟨i,d,g,h⟩ := k
  have u : x=label p z (i,d) := (p.symm_apply_eq.mpr g).symm
  have v : y=label p z (i,!d) := (p.symm_apply_eq.mpr h).symm
  have t := a _ (pairs_word.mpr ⟨i,rfl⟩)
  rw [u,v]
  cases d
  · exact t
  exact t.symm

theorem isolated (d : a≠b)
    (r : ∀ e∈pairsAtZero (atBase p z), Block.mark a.val b.val e.1=Block.mark a.val b.val e.2) :
    blank p a b z := by
  have h (i j) (t : Match p z i j) := located r t
  have k : Match p z a b := by
    by_cases y : a=z
    · obtain ⟨i,t⟩ := mate_any p (show b≠z by rw [←y];exact d.symm)
      have e := (Block.same_mark.mp (h _ _ t)).1.mp (Or.inr rfl)
      rcases e with e|e
      · exact ((mate_ne t).2.2 (y.symm.trans (Fin.ext e).symm)).elim
      exact ((mate_ne t).1 (Fin.ext e).symm).elim
    obtain ⟨i,t⟩ := mate_any p y
    have e := (Block.same_mark.mp (h _ _ t)).1.mp (Or.inl rfl)
    rcases e with e|e
    · exact ((mate_ne t).1 (Fin.ext e).symm).elim
    exact Fin.ext e ▸ t
  exact ⟨k,fun i j t => congrArg Prod.snd (h i j t)⟩

theorem color (t : blank p a b z) (v : Match p z x y) :
    Block.mark a.val b.val x.val=Block.mark a.val b.val y.val := by
  have k {x y : H m} (l : Match p z x y) : x=a ∨ x=b → y=a ∨ y=b := by
    rintro (rfl|rfl)
    · exact .inr (p.injective (pair_unique l t.1))
    exact .inl (p.injective (pair_unique l (mate_flip t.1)))
  unfold Block.mark
  apply Prod.ext
  · simp only [decide_eq_decide,Fin.val_inj]
    exact ⟨k v,k (mate_flip v)⟩
  exact t.2 _ _ v

theorem colors {c d : H m} (l : blank p a d z) (r : blank p b c z) :
    Block.test (word p) a.val b.val c.val d.val := by
  refine ⟨atBase p z,recut p z,?_⟩
  intro e t
  obtain ⟨i,rfl⟩ := pairs_word.mp t
  exact Prod.ext (color l (matched p z i false)) (color r (matched p z i false))

end
end PetalProbability.Flow
