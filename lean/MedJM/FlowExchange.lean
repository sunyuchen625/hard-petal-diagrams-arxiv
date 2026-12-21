import FlowMatch

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

structure Split (u v : H m) : Prop where
  sep : u≠v
  left : u≠v+1
  right : u+1≠v

theorem Split.turn (t : Split u v) : Split v u := ⟨t.sep.symm,t.right.symm,t.left.symm⟩
theorem Split.dist (t : Split u v) :
    2≤(v-u).val ∧ (v-u).val+1<2*m+5 := by
  have i := mt Fin.ext t.sep
  have j := mt (order v u).mp t.left
  have k := mt (order u v).mp (Ne.symm t.right)
  unfold Omega.Suc at j k
  rw [difference]
  split <;> omega

theorem Split.end_index (_t : Split u v) :
    u▹(v-u).val=v ∧ u▹((v-u).val+1)=v+1 := by
  have e : u▹(v-u).val=v := by rw [atN,Fin.ofNat_val_eq_self,add_sub_cancel]
  exact ⟨e,by rw [←step,e]⟩

theorem frame (t : Split u v) :
    Block.Frame (2*m+5) u.val (u+1).val v.val (v+1).val :=
  ⟨by omega,u.isLt,Fin.isLt _,v.isLt,Fin.isLt _,(order ..).mpr rfl,(order ..).mpr rfl,
    mt Fin.ext t.sep,mt Fin.ext t.left,mt Fin.ext t.right,mt Fin.ext (fun h => t.sep (add_right_cancel h))⟩

theorem segment (t : Split u v) (i : H m) :
    i∈arc (u+1) v ↔ (i-u).val∈Ico 2 (v-u).val := by
  rw [in_arc,mem_Ico,show i-(u+1)=i-u-1 by abel,show v-(u+1)=v-u-1 by abel]
  have k := t.dist
  rw [difference _ (1:H m),difference _ (1:H m),Fin.val_one]
  split_ifs <;> omega

theorem cut (t : Split u v) (l : blank p u (v+1) z) (r : blank p (u+1) v z) :
    ExchangeAt p.symm (p z) u 0 (v-u).val := by
  have g := t.dist
  refine ⟨g.1,g.2,placed_pair (by omega) (by omega) ?_,placed_pair (by omega)
    (v-u).isLt ?_,?_⟩
  · rw [at0,t.end_index.2];exact l.1
  · rw [at1,t.end_index.1];exact r.1
  intro i
  have h := matched p z i false
  have k := (blank_iff.mp r).2 _ _ h
  rw [mem_erase,mem_erase,and_iff_right (mate_ne h).2.1.symm,
    and_iff_right (mate_ne h).2.2.symm,segment t,segment t] at k
  exact k

theorem find (e : Block.test (word p) u.val (u+1).val v.val (v+1).val)
    (g : Split u v) :
    ∃ z, ExchangeAt p.symm (p z) u 0 (v-u).val := by
  obtain ⟨w,t,k⟩ := e
  obtain ⟨z,rfl⟩ := recut_full t
  exact ⟨z,cut g (isolated g.left (fun _ a => congrArg Prod.fst (k _ a)))
    (isolated g.right (fun _ a => congrArg Prod.snd (k _ a)))⟩

end
end PetalProbability.Flow
