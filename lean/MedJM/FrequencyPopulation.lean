import FrequencyFull
import BlockInflate
import ChordOrbit
import HardPetal.Lanes.Orbit

namespace PetalProbability.Frequency
open Finset Chance Dinner Events PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Block Omega
variable {p q u v : Word} {i j k r s : ℕ}

def anchored (m : ℕ) (w : Word) :=
  IsPetalWord w ∧ w.length=n m ∧ w.head?=some 0

theorem represent (h : anchored m p) : ∃ z : Sample m, Events.word z=p := by
  obtain ⟨a,l,t⟩ := h
  have d (x : H m) : x.val<p.length := l.symm ▸ x.isLt
  let f : H m → H m := fun i => ⟨p[i.val]'(d i),by
    have e := a.mem_lt (List.getElem_mem (l:=p) (d i))
    exact e.trans_eq l⟩
  have e : Function.Injective f := by
    intro i j h
    have w : p[i.val]'(d i)=p[j.val]'(d j) := congrArg Fin.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff a.nodup).mp w)
  let g : P m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp e)
  have z : g 0=0 := by
    apply Fin.ext
    change p[0]'(d 0)=0
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem a.2.1] at t
    exact Option.some.inj t
  refine ⟨⟨g,z⟩,?_⟩
  apply List.ext_getElem
  · exact (word_length _).trans l.symm
  intro i _ b
  exact toWord_getElem g (i:=i) (b.trans_eq l)

theorem many {α : Type} [Fintype α] (f : α → Word)
    (inj : Function.Injective f) (good : ∀ i, anchored m (f i))
    (R : Sample m → Prop) (r : ∀ i z, Events.word z=f i → R z) :
    Fintype.card α ≤ count R := by
  choose g c using fun i => represent (good i)
  refine Fintype.card_le_of_injective (β:=↥(univ.filter R)) (fun i => ⟨g i,?_
    ⟩) ?_ |>.trans_eq (Fintype.card_coe _)
  · exact mem_filter.mpr ⟨mem_univ _,r _ _ (c i)⟩
  intro i j h
  apply inj
  rw [←c,←c,show g i=g j from congrArg Subtype.val h]

end
end PetalProbability.Frequency
