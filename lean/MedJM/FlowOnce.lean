import FlowExtras

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem cost_union {α : Type} {t : Finset α} (F : α → P m → Prop) {A : P m → Prop}
    (g : ∀ p, A p ↔ ∃ i∈t, F i p) :
    |Pr A - ∑ i∈t, Pr (F i)| ≤ mean (fun p => pairs t (fun i => F i p)) := by
  unfold Pr mean
  rw [←sums,abs_sub_comm,←Chance.sub]
  apply (abs_avg ..).trans
  refine mono fun p _ => ?_
  rw [g]
  exact (abs_of_nonneg (diff t (fun i => F i p)).1).trans_le (diff ..).2

theorem four : options.card=4 := by decide

theorem raw (h : 20≤m) (x : H m) :
    (∑ k∈options, Pr (added x k)) = (6/(N m-1))*Pr (mark x) := by
  have e (k : ℕ) :
      Pr (added x k)=Pr (mark x)*freq (room x) (x▹k) (x▹(k+2)) := by
    unfold added
    simp_rw [extra_iff]
    rw [Marks.joint,←panel]
    rfl
  obtain ⟨a,b,d,g⟩ := exit_rates h x
  simp only [e,←mul_sum]
  rw [mul_comm (Pr (mark x))]
  congr 1
  simp only [options,sum_insert (show 0∉({1,3,4}:Finset ℕ) by decide),
    sum_insert (show 1∉({3,4}:Finset ℕ) by decide),sum_insert (show 3∉({4}:Finset ℕ) by decide),
    sum_singleton,at0]
  norm_num
  rw [sym _ x _,sym _ (x▹1) _,a,b,d,g];ring

theorem counted (h : 20≤m) (x : H m) :
    |jointClear (out x)-∑ i∈options, jointClear (added x i)|≤4096/(N m)^4 := by
  let F := fun k (p : P m) => added x k p ∧ clear p
  have y (p : P m) : out x p ∧ clear p ↔ ∃ i∈options, F i p := by
    constructor
    · rintro ⟨⟨a,i,d,b⟩,l⟩;exact ⟨i,d,⟨a,b⟩,l⟩
    rintro ⟨i,d,⟨a,b⟩,l⟩;exact ⟨⟨a,i,d,b⟩,l⟩
  have k := Local.second (t:=options) (u:=univ) (F:=fun p i => F i p)
    (scale_pos m 4).le (fun i w j l e => (Series.le (fun _ t => ⟨t.1.1,t.2.1⟩)).trans
      (double_extra h x w l e))
  exact (cost_union F y).trans (k.trans_eq (by rw [four,scale];push_cast;ring))

theorem estimate (h : 20≤m) (x : H m) :
    |jointClear (out x)-Local.c*((6/(N m-1))*Pr (mark x))|≤1054720/(N m)^4 := by
  have g := bound_sum (t:=options) (F:=fun i => jointClear (added x i))
    (G:=fun i => Local.c*Pr (added x i)) (fun _ e => extra_clear h x e)
  rw [←mul_sum,raw h x,four] at g
  exact (tri (counted h x) g).trans_eq (by push_cast;ring)

end
end PetalProbability.Flow
