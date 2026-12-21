import FlowExchange

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def trans (u v : H m) : P m := (Equiv.swap u (u+1)).trans (Equiv.swap v (v+1))
def sm (x : H m) := trans (x▹1) (x▹4)
def lg (x : H m) := trans x (x▹5)

theorem eval (t : Split u v) (i : H m) :
    trans u v i=if i=u then u+1 else if i=u+1 then u else
      if i=v then v+1 else if i=v+1 then v else i := by
  have a := t.left
  have b := t.right
  have k := t.sep
  have r : u+1≠v+1 := fun h => k (add_right_cancel h)
  unfold trans
  rw [Equiv.trans_apply]
  split
  · next e => rw [e,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne b r]
  split
  · next e => rw [e,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne k a]
  next l j =>
    rw [Equiv.swap_apply_of_ne_of_ne l j]
    split
    · next e => rw [e,Equiv.swap_apply_left]
    split
    · next e => rw [e,Equiv.swap_apply_right]
    next d y => rw [Equiv.swap_apply_of_ne_of_ne d y]

theorem comm (t : Split u v) : trans u v=trans v u := by
  apply Equiv.ext; intro i
  rw [eval t,eval t.turn]
  have := t.left
  have := t.right
  have a := t.sep
  have : u+1≠v+1 := fun h => a (add_right_cancel h)
  split_ifs <;> first | rfl | grind

theorem inv (t : Split u v) : (trans u v).symm=trans u v := by
  rw [show (trans u v).symm=trans v u from by simp [trans],comm t]

theorem word_change (t : Split u v) (p : P m) :
    word ((trans u v).trans p)=(word p).map (Block.sw u.val (u+1).val v.val (v+1).val) := by
  apply List.ext_getElem
  · simp [length]
  intro i h k
  unfold word at *
  rw [List.getElem_map,toWord_getElem _ (by rw [toWord_length] at h;exact h),
    toWord_getElem _ (by rw [List.length_map,toWord_length] at k;exact k),Equiv.symm_trans_apply,inv t,eval t]
  simp only [Block.sw,apply_ite Fin.val,Fin.val_inj]

theorem framed {l : Word} (h : Block.circleX (word p) l) :
    ∃ u v : H m, Split u v ∧ Block.test (word p) u.val (u+1).val v.val (v+1).val ∧
      l=word ((trans u v).trans p) := by
  obtain ⟨a,b,c,d,t,g,rfl⟩ := h
  rw [length] at t
  let i : H m := ⟨a,t.ha⟩
  let j : H m := ⟨c,t.hc⟩
  have e : b=(i+1).val := congrArg Fin.val ((order i ⟨b,t.hb⟩).mp t.ab)
  have w : d=(j+1).val := congrArg Fin.val ((order j ⟨d,t.hd⟩).mp t.cd)
  have k : Split i j := ⟨mt (congrArg Fin.val) t.ac,fun l => t.ad ((congrArg Fin.val l).trans w.symm),
    fun l => t.bc (e.trans (congrArg Fin.val l))⟩
  exact ⟨i,j,k,by rw [←e,←w];exact g,by rw [word_change k,←e,←w]⟩

end
end PetalProbability.Flow
