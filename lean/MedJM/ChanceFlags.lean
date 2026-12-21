import ChanceMate

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev Flag (m : ℕ) := Bool × H m
def tip (a : Flag m) := if a.1 then a.2+1+1 else a.2+1
def supp (a : Flag m) : Finset (H m) := {a.2,a.2+1,a.2+1+1}
def event (a : Flag m) (p : P m) :=
  if a.1 then pairedPos (p (a.2+1)) (p a.2) (p (a.2+1+1)) else near (p a.2) (p (a.2+1))

abbrev U (i : H m) : Flag m := (false,i)
abbrev V (i : H m) : Flag m := (true,i)

variable {a b : Flag m} {p : P m}

theorem supp_card (a : Flag m) : (supp a).card ≤ 3 := by
  exact card_le_three

theorem ext_event (a : Flag m) : Reads (supp a) (event a) := by
  intro p q h
  simp only [event,h _ (show a.2 ∈ supp a by simp [supp]),
    h _ (show a.2+1 ∈ supp a by simp [supp]),h _ (show a.2+1+1 ∈ supp a by simp [supp])]

theorem occurs (e : event a p) : near (p a.2) (p (tip a)) := by
  unfold event at e
  unfold tip
  split <;> split at e <;> first | contradiction | exact pair_near e | exact e

theorem ends (a : Flag m) : a.2≠tip a ∧ a.2∈supp a ∧ tip a∈supp a := by
  unfold tip
  split
  · exact ⟨(Switch.two _).symm,by simp [supp],by simp [supp]⟩
  · exact ⟨(apart _).symm,by simp [supp],by simp [supp]⟩

theorem singleU (x : H m) : Pr (event (U x))=2/(N m-1) := prob_edge (apart x).symm
theorem singleV (x : H m) : Pr (event (V x))=1/(N m-2) :=
  prob_pair (apart x).symm (Switch.two x) (apart _)

theorem forward (x : H m) (i : ℕ) (a : 1 ≤ i) (b : i≤4) :
    x+(⟨i,by omega⟩:H m)≠x := by
  intro e
  have h := congrArg Fin.val (add_left_cancel (e.trans (add_zero x).symm))
  change i=0 at h
  omega

theorem unusual (d : a≠b) :
    (a.2∉({b.2,tip b}:Finset (H m))) ∨ (tip a∉({b.2,tip b}:Finset (H m))) := by
  by_contra! k
  simp only [mem_insert,mem_singleton] at k
  rcases k with ⟨h|h,l|l⟩
  · exact (ends a).1 (h.trans l.symm)
  · apply d
    rcases a with ⟨f,x⟩
    rcases b with ⟨g,y⟩
    change x=y at h
    subst y
    cases f <;> cases g <;> first | rfl | exact ((apart (x+1)) l).elim | exact ((apart (x+1)) l.symm).elim
  · have v : (1:H m) + 1=⟨2,by omega⟩ := by
      apply Fin.ext;rw [Fin.val_add];simp
    have w : (1:H m) + (1+1)=⟨3,by omega⟩ := by
      rw [v];apply Fin.ext;rw [Fin.val_add];simp
    have z : (1:H m) + (1+(1+1))=⟨4,by omega⟩ := by
      rw [w];apply Fin.ext;rw [Fin.val_add];simp
    simp only [tip,h] at l
    split at l <;> split at l <;> simp only [add_assoc] at l
    · rw [z] at l;exact forward _ 4 (by decide) (by decide) l
    · rw [w] at l;exact forward _ 3 (by decide) (by decide) l
    · rw [w] at l;exact forward _ 3 (by decide) (by decide) l
    · rw [v] at l;exact forward _ 2 (by decide) (by decide) l
  · exact (ends a).1 (h.trans l.symm)

end
end PetalProbability.Chance
