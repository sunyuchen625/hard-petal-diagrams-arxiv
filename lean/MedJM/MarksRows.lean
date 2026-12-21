import MarksPin

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

theorem diagonal (s : Panel m) (x : H m) : freq s x x=0 := by
  simp only [freq,adj,no_near,no (not_false)]
  simp [avg]

theorem row (f : Free s S) (n : s.Nonempty) (i : x∈S) (j : y∉S) :
    (N m-S.card)*freq s x y+∑ z∈S, freq s x z=2 := by
  have l := expose f j (fun p t => bit (near (p x) t))
    (fun p q e => by rw [e _ i])
  unfold freq adj
  rw [l,←sums,←Chance.add,←const n 2]
  refine same fun p _ => ?_
  rw [add_comm,sum_add_sum_compl]
  exact (Equiv.sum_comp p (fun z => bit (near (p x) z))).trans (count_near _)

theorem present {α : Type} {t : Finset α} {A : α → Prop}
    (e : 0<avg t (fun p => bit (A p))) : (t.filter A).Nonempty := by
  by_contra! h;rw [pr,h,card_empty,Nat.cast_zero,zero_div] at e;exact lt_irrefl _ e

theorem positive (h : 20≤m) (x : ℝ) (t : x≤20) : 0<N m-x := by
  linarith [big (show 10≤m by omega)]

theorem single (o : a≠b) (i : z≠a) (j : z≠b) : Pr (pair z a b)=1/(N m-2) :=
  prob_pair i.symm o.symm j.symm

theorem one_nonempty (h : 20≤m) (o : a≠b) (i : z≠a) (j : z≠b) :
    (sole z a b).Nonempty := by
  apply present
  change 0<Pr (pair z a b)
  rw [single o i j];exact one_div_pos.mpr (positive h _ (by norm_num))

theorem prescribed (s : Panel m) (n : s.Nonempty) (e : ∀ p∈s, Match p z a b) :
    freq s a b=1 := (same (fun p t => yes (show adj a b p from pair_near (e p t)))).trans (const n _)

theorem base_rate (o : a≠b) (i : z≠a) (j : z≠b) :
    freq (sole z a b) z a = 2/(N m-1) := by
  have g (p : P m) (_ : p∈univ) (y) (t : Match p z a y) : y∉({z,a}:Finset (H m)) :=
    by simp [(mate_ne t).2.2.symm,(mate_ne t).1.symm]
  exact (forget (b:=b) (full {z,a}) univ_nonempty (by simp) (by simp) i.symm
    (by simp [j.symm,o.symm]) g (by simp) (by simp)).trans (prob_edge i)

theorem one_other (h : 20≤m) (o : a≠b) (i : z≠a) (j : z≠b)
    (xv : x∉({z,a,b}:Finset (H m))) :
    freq (sole z a b) a x=1/(N m-1) := by
  have n := one_nonempty h o i j
  have k := row (free_sole z a b) n (x:=a) (by simp) xv
  rw [sum_insert (by simp [i,j]),sum_insert (by simp [o]),sum_singleton,diagonal,
    prescribed _ n (z:=z) (fun _ l => in_sole.mp l),sym _ a z,base_rate o i j] at k
  simp [i,j,o] at k
  have t := positive h 1 (by norm_num)
  have v := positive h 3 (by norm_num)
  apply mul_left_cancel₀ v.ne'
  field_simp at k
  rw [←mul_div_assoc,mul_one,eq_div_iff t.ne']
  linarith

end
end PetalProbability.Marks
