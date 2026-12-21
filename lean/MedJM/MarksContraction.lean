import MarksRates

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

open Dinner
variable {G : Graph m} {e : Edge m}

def start (p : P m) (e : Edge m) : H m :=
  if p e.2=p e.1+1 then p e.1 else p e.2

theorem endpoints (a : joins p e) :
    (p e.1=start p e ∧ p e.2=start p e+1) ∨ (p e.2=start p e ∧ p e.1=start p e+1) := by
  unfold start
  split
  · next h => exact .inl ⟨rfl,h⟩
  next h => exact .inr ⟨rfl,Or.resolve_left a h⟩

theorem start_inj (g : simple G) (h : contains G p) : Set.InjOn (start p) G := by
  intro a i b j d
  have k := endpoints (h a i)
  rw [d] at k
  have v : a=b ∨ a.swap=b := by
    rcases k with k|k <;> rcases endpoints (h b j) with w|w
    · exact .inl (Prod.ext (p.injective (k.1.trans w.1.symm)) (p.injective (k.2.trans w.2.symm)))
    · exact .inr (Prod.ext (p.injective (k.2.trans w.2.symm)) (p.injective (k.1.trans w.1.symm)))
    · exact .inr (Prod.ext (p.injective (k.1.trans w.1.symm)) (p.injective (k.2.trans w.2.symm)))
    exact .inl (Prod.ext (p.injective (k.2.trans w.2.symm)) (p.injective (k.1.trans w.1.symm)))
  exact v.resolve_right (fun r => (g a i).2 (r.symm ▸ (show b∈G from j)))

theorem transport (h : contains G p) :
    Dinner.weight G=Dinner.weight (edges (G.image (start p))) := by
  let r : Equiv.Perm (P m) := Equiv.equivCongr p (Equiv.refl _)
  have k (q : P m) (x : H m) : r q (p x)=q x := by
    change q (p.symm (p x))=q x;rw [Equiv.symm_apply_apply]
  have t (q : P m) (e) (a : e∈G) :
      joins q e ↔ joins (r q) (Dinner.arc (start p e)) := by
    change near (q e.1) (q e.2) ↔ near (r q (start p e)) (r q (start p e+1))
    rcases endpoints (h e a) with ⟨l,y⟩|⟨l,y⟩
    · rw [←y,←l,k,k]
    rw [←y,←l,k,k,near_symm]
  have v (q) : contains G q ↔ contains (edges (G.image (start p))) (r q) := by
    constructor
    · intro y i a
      obtain ⟨j,b,rfl⟩ := mem_image.mp a
      obtain ⟨e,f,rfl⟩ := mem_image.mp b
      exact (t _ _ f).mp (y _ f)
    exact fun y i a => (t _ _ a).mpr (y _ (mem_image_of_mem _ (mem_image_of_mem _ a)))
  unfold Dinner.weight Pr mean avg
  congr 1
  exact sum_equiv r (by simp) (fun q _ => congrArg bit (propext (v q)))

theorem contraction (g : simple G) (b : G.card<n m) :
    ((M m).descFactorial G.card:ℝ)*Dinner.weight G≤2^G.card := by
  by_cases e : ∃ p, contains G p
  · obtain ⟨p,h⟩ := e
    have k := card_image_of_injOn (start_inj g h)
    have u := exact_probability (G.image (start p)) (k.symm ▸ b)
    rw [k,←transport h] at u
    rw [u]
    exact mul_le_of_le_one_right (by positivity) (half _).1
  have w : Dinner.weight G=0 := by
    unfold Dinner.weight Pr mean
    exact (same (g:=fun _ => 0) (fun p _ => no (fun t => e ⟨p,t⟩))).trans (const univ_nonempty 0)
  rw [w,mul_zero];positivity

end
end PetalProbability.Marks
