import OrbitTypical

namespace PetalProbability.Sample
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

open Events

theorem of_word {w : Word} (h : IsPetalWord w) (l : w.length=2*m+5) (z : w[0]! = 0) :
    ∃ p : Sample m, Events.word p=w := by
  let f : H m → H m := fun i =>
    ⟨w[i.val]'(by rw [l];exact i.isLt),lt_of_lt_of_eq (h.mem_lt (List.getElem_mem ..)) l⟩
  have d : Function.Injective f := by
    intro a b e
    apply Fin.ext
    have a' : a.val < w.length := by rw [l];exact a.isLt
    have b' : b.val < w.length := by rw [l];exact b.isLt
    have k : w[a.val] = w[b.val] := congrArg Fin.val e
    exact h.nodup.getElem_inj_iff.mp k
  let g : P m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp d)
  have j : g 0=0 := by
    rw [getElem!_pos _ _ (by omega)] at z
    exact Fin.ext z
  refine ⟨⟨g,j⟩,?_⟩
  change toWord g = w
  apply List.ext_getElem
  · rw [l,toWord_length]
  intro i a b
  rw [toWord_getElem _ (by omega)]
  rfl

end
end PetalProbability.Sample
