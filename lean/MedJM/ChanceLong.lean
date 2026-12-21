import ChanceInterval

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {x y z u v : H m} {p : P m} {j : ℕ}

def loose (x y z : H m) (p : P m) :=
  isolate x y z ((arc x y).erase z) p

theorem even (e : loose x y z p) :
    ∃ j, ((arc x y).erase z).card=2*j ∧
      (gap x y=2*j ∨ gap x y=2*j+1) := by
  have c := code_size e.2 (notMem_erase _ _)
  refine ⟨_,c,?_⟩
  unfold gap
  by_cases k : z∈arc x y
  · rw [card_erase_of_mem k] at c
    have := card_pos.mpr (show (arc x y).Nonempty from ⟨_,k⟩)
    omega
  rw [erase_eq_of_notMem k] at c ⊢
  exact Or.inl c

theorem one_pair (e : loose x y z p) (a : 2≤gap x y) :
    ∃ i ∈ arc x y, ∃ j ∈ arc x y, i≠j ∧ near (p i) (p j) := by
  obtain ⟨j,c,d⟩ := even e
  obtain ⟨i,b⟩ := card_pos.mp (show 0<((arc x y).erase z).card by omega)
  obtain ⟨v,t⟩ := mate_any p (mem_erase.mp b).1
  have g := (e.2 _ _ t).mp b
  exact ⟨i,mem_of_mem_erase b,v,mem_of_mem_erase g,(mate_ne t).1,pair_near t⟩

def small_side (x y : H m) (p : P m) :=
  2≤gap x y ∧ gap x y≤3 ∧ ∃ z, loose x y z p

theorem small_side_bound (h : 10≤m) (x y : H m) :
    Pr (small_side x y) ≤ 144/(N m)^2 := by
  by_cases g : gap x y≤3 ∧ x≠y
  · let Q := fun p : P m => fun t : H m × H m =>
      near (p x) (p y) ∧ near (p t.1) (p t.2)
    let T := (arc x y ×ˢ arc x y).filter fun t => t.1≠t.2
    have k : (T.card:ℝ) ≤ 9 := by
      norm_cast
      refine (card_filter_le ..).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul g.1 g.1
    have s : ∀ p∈univ, small_side x y p → ∃ i∈T, Q p i := by
      rintro p _ ⟨a,_,z,e⟩
      obtain ⟨i,u,j,v,b,t⟩ := one_pair e a
      exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨u,v⟩,b⟩,pair_near e.1,t⟩
    have r (i) (a : i∈T) : avg univ (fun p => bit (Q p i)) ≤ 16/(N m)^2 := by
      obtain ⟨l,d⟩ := mem_filter.mp a
      have v := (mem_product.mp l).1
      apply two_edges h _ _ _ _ (mem_filter.mp a).2 g.2
      left
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun k => (no_ends x y).1 (k ▸ v),fun k => (no_ends x y).2 (k ▸ v)⟩
    exact (union_bound T Q s r).trans ((mul_le_mul_of_nonneg_right k (by positivity)).trans_eq
      (by ring))
  have v (p) : ¬small_side x y p := fun ⟨_,l,_,k⟩ => g ⟨l,(mate_ne k.1).1⟩
  simp only [Pr,mean,avg,no (v _),sum_const_zero,zero_div]
  positivity

def level (x y z : H m) (j : ℕ) (p : P m) :=
  loose x y z p ∧ ((arc x y).erase z).card=2*j

theorem level_bound (x y z : H m) (h : j≤m+1) :
    Pr (level x y z j) ≤ f (m+1) j/(N m-2) := by
  by_cases k : ∃ p, level x y z j p
  · obtain ⟨p,t,d⟩ := k
    obtain ⟨a,b,c⟩ := mate_ne t.1
    exact (mono fun _ _ => bit_le And.left).trans (isolation_bound a b c (off _ _ _) d h)
  push Not at k
  simp only [Pr,mean,avg,no (k _),sum_const_zero,zero_div]
  have v : 0<N m-2 := by unfold N;linarith [Nat.cast_nonneg (α:=ℝ) m]
  unfold PetalProbability.f
  positivity

end
end PetalProbability.Chance
