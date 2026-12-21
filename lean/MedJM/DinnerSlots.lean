import DinnerCut

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {x y i j : H m} {s u v a b : J m} {p : P m}

def linked (u v : J m) := v=u+1 ∨ u=v+1
def first (u v : J m) := if v=u+1 then v else u

theorem before (w : linked u v) :
    (u=first u v-1 ∧ v=first u v) ∨ (u=first u v ∧ v=first u v-1) := by
  rcases w with rfl | rfl
  · simp [first]
  simp [first,(two_ne _).symm]

theorem sharing (c : linked u v) (d : linked a b) (e : first u v=first a b) :
    (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  have l := before c
  rw [e] at l
  rcases l with ⟨h,k⟩|⟨h,k⟩ <;> rcases before d with ⟨g,t⟩ | ⟨g,t⟩
  · exact .inl ⟨h.trans g.symm,k.trans t.symm⟩
  · exact .inr ⟨h.trans t.symm,k.trans g.symm⟩
  · exact .inr ⟨h.trans t.symm,k.trans g.symm⟩
  exact .inl ⟨h.trans g.symm,k.trans t.symm⟩

theorem forward (b : H m) (u v : J m) :
    chart b (some v)=chart b (some u)+1 ↔ v=u+1 ∧ v≠0 := by
  rw [slot,slot,add_assoc b,add_right_inj,Fin.ext_iff,Fin.ext_iff,ne_eq,Fin.ext_iff]
  rw [Fin.val_add,Fin.val_add]
  simp only [Fin.val_succ,Fin.val_one,Fin.val_zero]
  change (v.val+1=(u.val+1+1)%(M m+1)) ↔ v.val=(u.val+1)%M m ∧ v.val≠0
  have t := u.isLt
  rcases (show u.val+1<M m ∨ u.val+1=M m by omega) with w|w
  · rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt w];omega
  rw [w,Nat.mod_self,Nat.mod_self]
  omega

theorem consecutive (b : H m) (s u v : J m) :
    near (chart b (some (u+s))) (chart b (some (v+s))) ↔
    linked u v ∧ s≠ -first u v := by
  unfold near
  rw [forward,forward,add_right_comm u s 1,add_right_comm v s 1,
    add_left_inj,add_left_inj,add_comm v s,add_comm u s,ne_eq,ne_eq,
    add_eq_zero_iff_eq_neg,add_eq_zero_iff_eq_neg]
  unfold linked first
  split
  · next e =>
    have t : u≠v+1 := by rw [e];exact (two_ne _).symm
    tauto
  tauto

def beside (u s : J m) := s= -u ∨ s= -(u+1)

theorem chart_beside (b : H m) (u s : J m) :
    near b (chart b (some (u+s))) ↔ beside u s := by
  rw [near,slot,add_right_inj,add_assoc,show (b=b+((u+s).succ+1)) ↔
    (0:H m)=(u+s).succ+1 by conv_rhs => rw [←add_right_inj (a:=b),add_zero]]
  rw [Fin.ext_iff,Fin.ext_iff,Fin.val_zero,Fin.val_add,Fin.val_one,Fin.val_succ]
  rw [beside,←add_eq_zero_iff_eq_neg,←add_eq_zero_iff_eq_neg,add_comm s u,←add_assoc,
    add_comm s u,Fin.ext_iff,Fin.ext_iff,Fin.val_zero,Fin.val_add (u+s) 1,Fin.val_one]
  have t := (u+s).isLt
  change ((u+s).val+1=1 ∨ 0=((u+s).val+1+1)%(M m+1)) ↔
    (u+s).val=0 ∨ ((u+s).val+1)%M m=0
  rcases (show (u+s).val+1<M m ∨ (u+s).val+1=M m by omega) with w|w
  · rw [Nat.mod_eq_of_lt (by omega : (u+s).val+1+1<M m+1),Nat.mod_eq_of_lt w]
    simp
  rw [w,Nat.mod_self,Nat.mod_self]
  omega

end
end PetalProbability.Dinner
