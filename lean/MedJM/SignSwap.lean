import SignBalance

namespace HardPetal.Sign
noncomputable section

variable {p : Word} {m w x y a b : ℕ}

theorem Good.swapped (g : m+2≤w) (v : Good m w x y) :
    Good m w (swapMW m w x) (swapMW m w y) := by
  obtain ⟨i,j,k,l,_⟩ := swapMW_eval_lt m w m g
  have A := i rfl
  have B := (swapMW_eval_lt m w (m+1) g).2.1 rfl
  have C := (swapMW_eval_lt m w w g).2.2.1 rfl
  have D := (swapMW_eval_lt m w (w+1) g).2.2.2.1 rfl
  rcases v with (v|v|v)
  · right; left; rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Joins,A,D]
  · left; rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Joins,B,C]
  · have z (t : ℕ) (r : Inside m w t ∨ Outside m w t) : swapMW m w t=t := by
      unfold Inside Outside at r
      exact (swapMW_eval_lt m w t g).2.2.2.2 (by omega) (by omega) (by omega) (by omega)
    rw [z x (by tauto),z y (by tauto)]
    exact .inr (.inr v)

theorem Paired.swapped (g : m+2≤w) (v : Paired m w p) : Paired m w (p.map (swapMW m w)) := by
  intro a b r
  rw [pairsAdj_map,List.mem_map] at r
  obtain ⟨⟨x,y⟩,u,h⟩ := r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact (v x y u).swapped g

theorem Edge.mapped (e : Edge p a b) (s : ℕ → ℕ) : Edge (p.map s) (s a) (s b) := by
  obtain ⟨x,y,u,h⟩ := e
  refine ⟨s x,s y,?_,?_⟩
  · rw [pairsAdj_map,List.mem_map]
    exact ⟨(x,y),u,rfl⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Joins]

theorem unchanged (g : m+2≤w) {i : ℕ} (a : i≠m+1) (b : i≠w+1) (s : Word) :
    mask (s.map (swapMW m w)) i=mask s i := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have h : test (swapMW m w x) i=test x i := by
      unfold test swapMW; split_ifs <;> first | rfl | omega
    simp only [List.map_cons,mask_cons,Pi.mul_apply,h,ih]

theorem adjacent (i : ℕ) (s : Word) (d : s.Nodup) :
    mask s (i+1) = if i∈s then -mask s i else mask s i := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    by_cases a : i=x
    · subst x; simp [test,ih v,u]
    have z : test x (i+1)=test x i := by unfold test; split_ifs <;> first | rfl | omega
    simp only [List.mem_cons,a,false_or,mask_cons,Pi.mul_apply,ih v,z]
    split <;> simp

theorem swapped_mem (g : m+2≤w) (i : ℕ) :
    i∈p.map (swapMW m w) ↔ swapMW m w i∈p := by
  constructor
  · intro u
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp u
    rwa [swapMW_invol m w g]
  · intro u; exact List.mem_map.mpr ⟨_,u,swapMW_invol m w g i⟩

end
end HardPetal.Sign
