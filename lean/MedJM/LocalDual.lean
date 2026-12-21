import LocalCorrect

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

theorem transpose (S : Finset (H m)) (p q : P m) :
    q∈pool S p ↔ q.symm∈pool (S.image p) p.symm := by
  rw [inside,inside]
  constructor
  · intro h i k
    obtain ⟨x,u,rfl⟩ := mem_image.mp k
    rw [Equiv.symm_apply_apply,←h x u,Equiv.symm_apply_apply]
  intro h i k
  have a := h _ (mem_image_of_mem p k)
  rw [Equiv.symm_apply_apply] at a
  exact (congrArg q a).symm.trans (q.apply_symm_apply _)

theorem invert (S : Finset (H m)) (p : P m) (F : P m → ℝ) :
    avg (pool S p) (fun r => F r.symm)=avg (pool (S.image p) p.symm) F := by
  let e := Equiv.symmEquiv (H m) (H m)
  have k (q) : q∈pool S p ↔ e q∈pool (S.image p) p.symm := transpose S p q
  unfold avg
  rw [card_equiv e k]
  congr 1
  exact sum_equiv e k (fun _ _ => rfl)

theorem fixed_both : i∈fixed S ↔ i∈S ∧ i+1∈S := by simp [fixed,loose]
theorem by_ends (S : Finset (H m)) (p : P m) : 2*block S p =
    ∑ x∈S, ∑ y∈S, bit (near x y ∧ near (p x) (p y)) := by
  let g := fun x => bit (x∈S ∧ x+1∈S ∧ near (p x) (p (x+1)))
  have a : block S p=∑ x, g x := by
    unfold block fixed count
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold g edge loose
    by_cases k : x∈S <;> by_cases l : x+1∈S <;> simp [k,l]
  have b (x : H m) : (if x∈S then ∑ y∈S, bit (near x y ∧ near (p x) (p y)) else 0)=
      g x + g (x-1) := by
    have t (y : H m) :
        (if y∈S then bit (near x y ∧ near (p x) (p y)) else 0) =
        (if y=x+1 then bit (x+1∈S ∧ near (p x) (p (x+1))) else 0)+
        (if y=x-1 then bit (x-1∈S ∧ near (p (x-1)) (p x)) else 0) := by
      have d : x+1≠x-1 := fun e => Switch.two _ (eq_sub_iff_add_eq.mp e)
      by_cases i : y=x+1
      · subst y;by_cases h : x+1∈S <;> simp [d,h,near]
      by_cases j : y=x-1
      · subst y;by_cases h : x-1∈S <;>
          simp [i,h,show near x (x-1) from .inr (sub_add_cancel ..).symm,near_symm (p x)]
      have v : ¬near x y := fun e => e.elim i (fun t => j (eq_sub_iff_add_eq.mpr t.symm))
      simp [i,j,v]
    by_cases k : x∈S
    · rw [ite_eq_left k,←show univ.filter (·∈S)=S by simp,sum_filter]
      simp only [t,sum_add_distrib];simp [g,k]
    simp [g,k]
  rw [a,two_mul]
  have r := Equiv.sum_comp (Equiv.subRight (1:H m)) g
  calc
    _ = ∑ x, (g x+g (x-1)) := by rw [sum_add_distrib];exact congrArg ((∑ x, g x)+·) r.symm
    _ = _ := by simp_rw [←b];simp

theorem dual (S : Finset (H m)) (p : P m) : block (S.image p) p.symm=block S p := by
  have e : 2*block (S.image p) p.symm=2*block S p := by
    rw [by_ends,by_ends,sum_image p.injective.injOn]
    exact sum_congr rfl fun x _ => by
      rw [sum_image p.injective.injOn]
      exact sum_congr rfl fun y _ => by simp only [Equiv.symm_apply_apply, and_comm]
  linarith

theorem ordered {α : Type} (t : Finset α) (f : α → Prop) :
    pairs t f = count t f ^ 2 - count t f := by
  rw [eq_sub_iff_add_eq,pairs,count,←sum_add_distrib,sq,sum_mul]
  refine sum_congr rfl fun i a => ?_
  rw [mul_sum,←add_sum_erase _ (fun j => bit (f i)*bit (f j)) a]
  simp only [and_mul,and_self,add_comm]

theorem dual_collision (S : Finset (H m)) (p : P m) :
    collision (S.image p) p.symm=collision S p := by
  unfold collision
  rw [ordered,ordered]
  change block (S.image p) p.symm ^ 2-block (S.image p) p.symm=block S p ^ 2-block S p
  rw [dual]

theorem full_block (p : P m) : block univ p=w p := by
  have k : fixed (univ:Finset (H m))=univ := by ext;simp [fixed_both]
  unfold block;rw [k];rfl

theorem reverse (p : P m) : w p.symm=w p := by
  have l := dual univ p
  rwa [show univ.image p=univ by ext;simp,full_block,full_block] at l

theorem no_hits (p : P m) : clear p ↔ w p=0 := by
  unfold w
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => nn _)]
  exact ⟨fun b i _ => no (b i), fun b i k => by have := b i (mem_univ _);simp [k] at this⟩

theorem reverse_clear (p : P m) : clear p.symm ↔ clear p := by rw [no_hits,reverse,←no_hits]
theorem symmetric (p : P m) : score p.symm=score p := by rw [score,reverse_clear,reverse,score]

end
end PetalProbability.Local
