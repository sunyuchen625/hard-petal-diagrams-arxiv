import ChanceEncoding

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {x y z u v : H m} {p : P m}

def arc (x y : H m) := univ.filter fun i => 0<(i-x).val ∧ (i-x).val<(y-x).val
def other (x : H m) (a : ℕ) := Fin.ofNat (2*m+5) (a+1) + x
def gap (x y : H m) := (arc x y).card

theorem in_arc : z ∈ arc x y ↔ 0<(z-x).val ∧ (z-x).val<(y-x).val := by simp [arc]
theorem no_ends (x y : H m) : x ∉ arc x y ∧ y ∉ arc x y := by simp [in_arc]

theorem difference (u v : H m) :
    (u-v).val=if v.val≤u.val then u.val-v.val else 2*m+5+u.val-v.val := by
  rw [Fin.val_sub]
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  rw [Nat.mod_eq_of_lt (by omega)];omega

theorem length_arc (e : x≠y) : gap x y + 1=(y-x).val := by
  have w : 1≤(y-x).val := by
    have := mt Fin.ext e
    rw [difference]
    split <;> omega
  have h : gap x y=(Ico 1 (y-x).val).card := by
    apply card_bij fun z _ => (z-x).val
    · exact fun i a => mem_Ico.mpr (in_arc.mp a)
    · exact fun i _ j _ t => sub_left_inj.mp (Fin.ext t)
    intro i a
    have k := mem_Ico.mp a
    let t : H m := ⟨i,by omega⟩
    refine ⟨t+x,?_,?_⟩
    · rw [in_arc,add_sub_cancel_right];exact k
    rw [add_sub_cancel_right]
  rw [h,Nat.card_Ico];omega

theorem index (e : x≠y) : y=other x (gap x y) := by
  rw [other,length_arc e,Fin.ofNat_val_eq_self,sub_add_cancel]

theorem short_arc (e : x≠y) : gap x y ≤ m+1 ∨ gap y x ≤ m+1 := by
  have v := length_arc e
  have u := length_arc e.symm
  rw [difference] at v u
  have := mt Fin.ext e
  split at v <;> split at u <;> omega

theorem unit_arc (x : H m) : gap x (x+1)=0 := by
  have t := length_arc (apart x).symm
  rw [add_sub_cancel_left] at t
  change gap x (x+1)+1=1 at t
  omega

theorem one_arc (x : H m) : arc x (x+1+1)={x+1} := by
  have c : ((1:H m)+1).val=2 := by rw [Fin.val_add];simp
  ext y
  rw [in_arc,add_assoc,add_sub_cancel_left,c,mem_singleton]
  constructor
  · intro h
    have j : y-x=(1:H m) := Fin.ext (show (y-x).val=1 by omega)
    rw [sub_eq_iff_eq_add.mp j,add_comm]
  rintro rfl
  rw [add_sub_cancel_left]
  change 0<1 ∧ 1<2
  omega

theorem off (x y z : H m) : (arc x y).erase z ⊆ others x y z := by
  intro i a
  obtain ⟨t,k⟩ := mem_erase.mp a
  simp only [others,mem_compl,mem_insert,mem_singleton,not_or]
  exact ⟨fun e => (no_ends x y).1 (e ▸ k),fun e => (no_ends x y).2 (e ▸ k),t⟩

end
end PetalProbability.Chance
