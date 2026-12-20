import Bonferroni

/-! Inside one assigned fibre, the free whole slots match the heights
in an interval with no basepoint. Swap two heights, not two slots. -/
namespace PetalProbability.Match
open Finset
open scoped Classical
variable {m a y i j : ℕ} {p : Deal m} {s : Finset (Fin m × Bool)} {R : Finset ℕ}

def free (a y i : ℕ) : Prop := i≠0 ∧ i≠1 ∧ i≠a+2 ∧ i≠a+3 ∧ i≠y

structure Region (m a y : ℕ) (R : Finset ℕ) : Prop where
  valid : ∀ i ∈ R, i < 2*m+5 ∧ free a y i
  side : ∀ i ∈ R, ∀ j < 2*m+5, free a y j →
    (j ∈ R ↔ (j ∈ Ico 2 (a+2) ↔ i ∈ Ico 2 (a+2)))

def flip : Slot m → Slot m
  | none => none
  | some (t,b) => some (t,!b)

def mate (p : Deal m) (i : ℕ) :=
  if h : i<2*m+5 then (p (flip (p.symm ⟨i,h⟩))).val else i

theorem mate_slot (p : Deal m) (k : Slot m) : mate p (p k).val = (p (flip k)).val := by
  simp [mate,(p k).isLt]

private theorem in_free_slot (hp : p ∈ assigned m a y s) (k : Slot m) :
    free a y (p k).val ↔ ∃ u, freeSlot m u=k := by
  obtain ⟨h,b,_⟩:=(mem_filter.mp hp).2
  have inj (i : Slot m) : (p k).val=(p i).val ↔ k=i :=
    ⟨fun e => p.injective (Fin.ext e),fun e => congrArg (fun z => (p z).val) e⟩
  unfold free
  rw [← h.innerRight,← h.right,← h.left,← h.innerLeft,← b]
  simp only [Ne,inj]
  have align (t : Fin m × Bool) : freeSlot m t = some (some (some t.1),t.2) := rfl
  rcases k with _ | ⟨_ | (_ | z),d⟩
  · simp [align]
  · cases d <;> simp [align]
  · cases d <;> simp [align]
  · exact iff_of_true (by simp) ⟨(z,d),rfl⟩

theorem assigned_pair (reg : Region m a y R) (hp : p ∈ assigned m a y s)
    (hi : i ∈ R) : ∃ t d, (p (freeSlot m (t,d))).val=i ∧
      mate p i=(p (freeSlot m (t,!d))).val := by
  obtain ⟨r,f⟩:=reg.valid i hi
  obtain ⟨k,hk⟩:=p.surjective ⟨i,r⟩
  have eq : (p k).val=i:=congrArg Fin.val hk
  rw [← eq] at f ⊢
  obtain ⟨⟨t,d⟩,rfl⟩:=(in_free_slot hp k).mp f
  exact ⟨t,d,rfl,mate_slot p _⟩

theorem assigned_closed (reg : Region m a y R) (hw : whole s)
    (hp : p ∈ assigned m a y s) (hi : i ∈ R) :
    mate p i ∈ R ∧ mate p i≠i ∧ mate p (mate p i)=i := by
  obtain ⟨t,d,e,f⟩:=assigned_pair reg hp hi
  have g:=hw t
  rw [← (mem_filter.mp hp).2.2.2] at g
  simp only [occupied,mem_filter,mem_univ,true_and] at g
  rw [f]
  refine ⟨?_,?_,?_⟩
  · apply (reg.side i hi _ (p _).isLt ((in_free_slot hp _).mpr ⟨_,rfl⟩)).mpr
    rw [← e]
    cases d
    · exact g.symm
    · exact g
  · rw [← e]
    exact fun h => by
      have k:=(freeSlot m).injective (p.injective (Fin.ext h))
      cases d <;> simp at k
  · rw [mate_slot]
    cases d <;> exact e

theorem assigned_avoids (reg : Region m a y R) (hp : p ∈ assigned m a y s)
    (hs : separated p) (hi : i ∈ R) : mate p i≠i+1 := by
  obtain ⟨t,d,e,f⟩:=assigned_pair reg hp hi
  rw [f,← e]
  cases d
  · exact Ne.symm (hs (some (some t))).1
  · exact Ne.symm (hs (some (some t))).2

end PetalProbability.Match
#print axioms PetalProbability.Match.assigned_closed
#print axioms PetalProbability.Match.assigned_avoids
