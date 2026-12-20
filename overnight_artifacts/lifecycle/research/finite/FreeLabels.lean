import SlotMatch

/-! Relabelling two free heights preserves the specified slots and
their two sides. Separation will be imposed only after this step. -/
namespace PetalProbability.Match
open Finset
open scoped Classical
variable {m a y : ℕ} {p : Deal m} {s : Finset (Fin m × Bool)} {R : Finset ℕ}
variable {x z : Height m}

private theorem val_swap (k : Height m) :
    (Equiv.swap x z k).val = Equiv.swap x.val z.val k.val := by
  by_cases h : k=x
  · simp [h]
  by_cases d : k=z
  · simp [d]
  rw [Equiv.swap_apply_of_ne_of_ne h d,Equiv.swap_apply_of_ne_of_ne
    (fun t => h (Fin.ext t)) (fun t => d (Fin.ext t))]

theorem preserve (reg : Region m a y R) (hx : x.val ∈ R) (hz : z.val ∈ R)
    (hp : p ∈ assigned m a y s) : p.trans (Equiv.swap x z) ∈ assigned m a y s := by
  obtain ⟨h,b,occ⟩:=(mem_filter.mp hp).2
  have v:=reg.valid _ hx
  have w:=reg.valid _ hz
  have fix (i : ℕ) (k : ¬ free a y i) : Equiv.swap x.val z.val i=i :=
    Equiv.swap_apply_of_ne_of_ne (fun e => k (e.symm ▸ v.2)) (fun e => k (e.symm ▸ w.2))
  have side (j : ℕ) : Equiv.swap x.val z.val j ∈ Ico 2 (a+2) ↔ j ∈ Ico 2 (a+2) := by
    have t:=(reg.side _ hx _ w.1 w.2).mp hz
    by_cases k : j=x.val
    · rw [k,Equiv.swap_apply_left]; exact t
    by_cases l : j=z.val
    · rw [l,Equiv.swap_apply_right]; exact t.symm
    rw [Equiv.swap_apply_of_ne_of_ne k l]
  refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [Equiv.trans_apply,val_swap,h.left]; exact fix _ (by simp [free])
  · rw [Equiv.trans_apply,val_swap,h.right]; exact fix _ (by simp [free])
  · rw [Equiv.trans_apply,val_swap,h.innerLeft]; exact fix _ (by simp [free])
  · rw [Equiv.trans_apply,val_swap,h.innerRight]; exact fix _ (by simp [free])
  · rw [Equiv.trans_apply,val_swap,b]; exact fix _ (by simp [free])
  · rw [← occ]; ext
    simp only [occupied,mem_filter,Equiv.trans_apply,val_swap,side]

theorem conjugate (p : Deal m) (x z i : Height m) :
    mate (p.trans (Equiv.swap x z)) (Equiv.swap x.val z.val i.val) =
      Equiv.swap x.val z.val (mate p i.val) := by
  obtain ⟨k,rfl⟩:=p.surjective i
  rw [mate_slot,← val_swap,← val_swap]
  exact mate_slot (p.trans (Equiv.swap x z)) k

theorem assigned_uniform (reg : Region m a y R) (hw : whole s) :
    Uniform (assigned m a y s) mate R := by
  refine ⟨fun _ hp _ hi => (assigned_closed reg hw hp hi).1,
    fun _ hp _ hi => (assigned_closed reg hw hp hi).2.1,
    fun _ hp _ hi => (assigned_closed reg hw hp hi).2.2,?_⟩
  intro v hv w hw
  let x : Height m:=⟨v,(reg.valid _ hv).1⟩
  let z : Height m:=⟨w,(reg.valid _ hw).1⟩
  refine ⟨fun p => p.trans (Equiv.swap x z),?_,?_⟩
  · intro p q h
    apply Equiv.ext
    intro u
    exact (Equiv.swap x z).injective (congrArg (fun a : Deal m => a u) h)
  · intro p hp
    exact ⟨preserve reg (x:=x) (z:=z) hv hw hp, fun i hi =>
      conjugate p x z ⟨i,(reg.valid _ hi).1⟩⟩

private theorem noHits (σ : ℕ → ℕ) (l n : ℕ)
    (none : ∀ i<n, σ (l+i)≠l+i+1) : hits σ l n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [hits,ite_eq_right (none n (by omega)),add_zero]
      exact ih (fun i hi => none i (by omega))

theorem fibre (reg : Region m a y R) (hw : whole s) {l : ℕ}
    (inc : ∀ i<R.card, l+i ∈ R) (hr : 4≤R.card) (even : R.card%2=0) :
    (((assigned m a y s).filter separated).card:ℝ) ≤ 3/8*(assigned m a y s).card := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    ((assigned_uniform reg hw).avoid inc hr even)
  intro p hp
  obtain ⟨g,b⟩:=mem_filter.mp hp
  exact mem_filter.mpr ⟨g,noHits _ _ _ (fun _ hi => assigned_avoids reg g b (inc _ hi))⟩

end PetalProbability.Match
#print axioms PetalProbability.Match.assigned_uniform
#print axioms PetalProbability.Match.fibre
