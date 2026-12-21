import DinnerAvoid

namespace PetalProbability.Frequency
open Finset Chance Dinner Events PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

def count (P : Sample m → Prop) := (univ.filter P).card

theorem total (P : Sample m → Prop) :
    (count P:ℝ)=(Nat.factorial (M m):ℝ)*prob P := by
  have p : 0<(Nat.factorial (M m):ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [prob,card_cyclicCycle,mul_div_cancel₀ _ p.ne']
  rfl

theorem full (p : P m) : X p=n m ↔ ∀ i, near (p i) (p (i+1)) := by
  unfold X W cnt
  rw [show n m=Fintype.card (H m) by rw [Fintype.card_fin],
    Finset.card_eq_iff_eq_univ,Finset.filter_eq_self]
  simp only [mem_univ,hit,forall_const]
  rfl

def fullRows (v : Sample m) := X v.val.symm=n m

theorem full_mass : moment m (n m)=prob (m:=m) fullRows := by
  let A : P m → Prop := fun p => X p.symm=n m
  have f (p : P m) (z : H m) : A ((Equiv.addLeft z).trans p) ↔ A p := by
    have e (x : H m) : (Equiv.addLeft z).symm x= -z+x := rfl
    simp only [A,full,Equiv.symm_trans_apply,e,near,add_assoc,add_right_inj]
  rw [show fullRows (m:=m)=(fun v => A v.val) by rfl,cyclic A f]
  apply same
  intro p _
  simp only [A,Equiv.symm_symm]
  rcases (bound_X p).eq_or_lt with a|a
  · rw [yes a,a,Nat.choose_self,Nat.cast_one]
  rw [no a.ne,Nat.choose_eq_zero_of_lt a,Nat.cast_zero]

theorem full_lower (m : ℕ) : 2≤count (m:=m) fullRows := by
  let f : Sample m := ⟨Equiv.refl _,rfl⟩
  let g : Sample m := ⟨Equiv.neg _,by simp⟩
  change 1<(univ.filter (fullRows (m:=m))).card
  refine one_lt_card.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,(full _).mpr
    (fun _ => .inl rfl)⟩,g,mem_filter.mpr ⟨mem_univ _,(full _).mpr ?_⟩,?_⟩
  · intro i
    right
    change -i= -(i+1)+1
    abel
  intro e
  have u := congrArg (fun v : Sample m => v.val 1) e
  change (1:H m) = -1 at u
  have k : (1:H m)+1=0 := by nth_rw 1 [u];exact neg_add_cancel _
  have t := congrArg Fin.val k
  rw [Fin.val_add,Fin.val_one,Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at t
  omega

end
end PetalProbability.Frequency
