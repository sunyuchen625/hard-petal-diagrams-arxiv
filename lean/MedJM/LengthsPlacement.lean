import SeriesInclusion

namespace PetalProbability.Lengths
open Finset Chance Local Marks Series
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

/-- The oriented-slot calculations from Petaluma.normalize, keeping
both actual transpositions for later steps of the descent. -/
private theorem place {p : Cycle m} {b x : Height m} {u v s t : ℕ}
    (h₁ : paired p b x u v) (h₂ : paired p b x s t) (hs : u ≠ s) (ht : u ≠ t) :
    ∃ o : Order m,
      (readAt b x o p (some (none,false))).val = u ∧
      (readAt b x o p (some (none,true))).val = v ∧
      (readAt b x o p (some (some none,false))).val = s ∧
      (readAt b x o p (some (some none,true))).val = t := by
  obtain ⟨i,d,h₀,h₁⟩ := h₁
  obtain ⟨j,c,h₂,h₃⟩ := h₂
  have hne : j ≠ i := by
    rintro rfl
    cases c <;> cases d <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
  refine ⟨(i,k,d,c),?_,?_,?_,?_⟩
  · cases d <;> exact h₀
  · cases d <;> exact h₁
  · cases c <;> exact h₂
  · cases c <;> exact h₃

private theorem rotate_val (p : Cycle m) (b x : Height m) (o : Order m)
    (r : Height m) (z : Slot m) :
    (readAt b (x+r) o p z).val = if r.val ≤ (readAt b x o p z).val then
      (readAt b x o p z).val-r.val else 2*m+5+(readAt b x o p z).val-r.val := by
  change (p (layout b o z)-(x+r)).val = _
  rw [← sub_sub]
  change (readAt b x o p z-r).val = _
  rw [Fin.val_sub]
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega


private theorem offBlocks (q : Deal m) (z : Fin m × Bool) :
    (q (freeSlot m z)).val ≠ (q (some (none,false))).val ∧
    (q (freeSlot m z)).val ≠ (q (some (none,true))).val ∧
    (q (freeSlot m z)).val ≠ (q (some (some none,false))).val ∧
    (q (freeSlot m z)).val ≠ (q (some (some none,true))).val := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro he <;> have := q.injective (Fin.ext he) <;> cases this

private theorem residual {p : Cycle m} {b x : Height m} {u w : ℕ} (h : ExchangeAt p b x u w)
    (o : Order m) (i : Fin m) :
    (readAt b x o p (freeSlot m (i,false))).val ∈ Ico (u+2) w ↔
      (readAt b x o p (freeSlot m (i,true))).val ∈ Ico (u+2) w :=
  h.closed (pairOrder o (some (some i)))

private theorem cast_point (x : H m) {i : ℕ} (k : i<2*m+5) :
    x+(⟨i,k⟩:H m)=x▹i := by
  unfold atN
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt k).symm

private theorem tail_left (x : H m) {u w : ℕ} (g : u+2≤w) (d : w+1<2*m+5) :
    (x+(⟨u,by omega⟩:H m))▹(w-u)=x▹w := by
  rw [cast_point,span,Nat.add_sub_of_le (by omega)]

theorem placed {p : P m} {b x : H m} {u w : ℕ} (h : ExchangeAt p b x u w) :
    ∃ y : H m, ∃ o : Order m, ∃ a ≤ m,
      Marked (readAt b y o p) a ∧ whole (occupied (readAt b y o p) a) ∧
      ((y=x▹u ∧ y▹(a+2)=x▹w) ∨ (y=x▹w ∧ y▹(a+2)=x▹u)) := by
  have gap := h.gap
  have top := h.top
  by_cases short : w-u-2 ≤ m
  · obtain ⟨o,h₀,h₁,h₂,h₃⟩ := place h.outer h.inner (by omega) (by omega)
    let r : Height m := ⟨u,by omega⟩
    refine ⟨x+r,o,w-u-2,short,?_,?_,?_⟩
    · constructor <;> rw [rotate_val] <;>
        simp only [h₀,h₁,h₂,h₃,r] <;> split <;> omega
    · intro i
      have hi := residual h o i
      simp only [occupied,mem_filter,mem_univ,true_and,rotate_val,mem_Ico,r] at hi ⊢
      split_ifs <;> omega
    · left
      rw [show w-u-2+2=w-u by omega]
      exact ⟨cast_point _ (by omega),tail_left x gap top⟩
  · obtain ⟨o,h₀,h₁,h₂,h₃⟩ := place h.inner.symm h.outer.symm (by omega) (by omega)
    let r : Height m := ⟨w,by omega⟩
    refine ⟨x+r,o,2*m+5-w+u-2,by omega,?_,?_,?_⟩
    · constructor <;> rw [rotate_val] <;>
        simp only [h₀,h₁,h₂,h₃,r] <;> split <;> omega
    · intro i
      have hi := residual h o i
      have hl := offBlocks (readAt b x o p) (i,false)
      have hr := offBlocks (readAt b x o p) (i,true)
      rw [h₀,h₁,h₂,h₃] at hl hr
      simp only [occupied,mem_filter,mem_univ,true_and,rotate_val,mem_Ico,r] at hi ⊢
      split_ifs <;> omega
    · right
      refine ⟨cast_point _ (by omega),?_⟩
      rw [show 2*m+5-w+u-2+2=2*m+5-w+u by omega,cast_point,span,
        show w+(2*m+5-w+u)=u+(2*m+5) by omega]
      unfold atN
      congr 1
      apply Fin.ext
      simp only [Fin.val_ofNat,Nat.add_mod_right]

end
end PetalProbability.Lengths
