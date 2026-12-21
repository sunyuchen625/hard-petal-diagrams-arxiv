import MarksConditional

namespace PetalProbability.Series
open Finset Chance Local Marks
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

variable {A B : P m → Prop}

abbrev on (A : P m → Prop) := univ.filter A
def jointClear (A : P m → Prop) := Pr (fun p => A p ∧ clear p)
def meanA (A : P m → Prop) (F : P m → ℝ) := avg (on A) F

theorem joint_mean (A : P m → Prop) (F : P m → ℝ) :
    Pr A*meanA A F=mean (fun p => bit (A p)*F p) :=
  (Chance.restrict ..).symm

theorem le (t : ∀ p, A p → B p) : Pr A ≤ Pr B := mono fun p _ => bit_le (t p)
theorem eq (t : ∀ p, A p ↔ B p) : Pr A=Pr B := same fun p _ => congrArg bit (propext (t p))

theorem multiply {a b r : ℝ} (u : 0≤a) (h : |b|≤r) : |a*b| ≤ a*r :=
  by rw [abs_mul,abs_of_nonneg u];exact mul_le_mul_of_nonneg_left h u

theorem tri {a b c s t : ℝ} (k : |a-b|≤s) (v : |b-c|≤t) :
    |a-c|≤s+t := (abs_sub_le ..).trans (add_le_add k v)

theorem bound_sum {α : Type} {t : Finset α} {F G : α → ℝ} {r : ℝ}
    (w : ∀ i∈t, |F i-G i|≤r) :
    |(∑ i∈t, F i)-(∑ i∈t, G i)|≤t.card*r := by
  rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum w)

theorem bound_sum_all {F : H m → ℝ} {v r : ℝ} (w : ∀ i, |F i-v|≤r) :
    |(∑ i, F i)-N m*v|≤N m*r := by
  have a := bound_sum (t:=univ) (G:=fun _ => v) (fun i _ => w i)
  rwa [sum_const,nsmul_eq_mul,card_univ,size] at a

theorem sum_bound {α : Type} {t : Finset α} {F : α → ℝ} {r : ℝ}
    (w : ∀ i∈t, F i≤r) : ∑ i∈t, F i≤t.card*r := by
  rw [←nsmul_eq_mul,←sum_const];exact sum_le_sum w

theorem sum_all {F : H m → ℝ} {r : ℝ} (w : ∀ i, F i≤r) :
    ∑ i, F i≤N m*r := by
  have a := sum_bound (t:=univ) (fun i _ => w i)
  rwa [card_univ,size] at a

theorem joint_cost {G : Pattern m} {k : ℕ} (h : 20≤m) (t : Specifies A G k) (l : k≤9)
    (f : Free (on A) S) (d : S.card≤17) (g : ∀ i, Marks.unit i∉G) :
    |jointClear A-c*Pr A| ≤ (4104/N m)*scale m k := by
  have z := pos m
  let B := fun p => A p ∧ off S p
  have e : |Pr B-c*Pr A| ≤ 3900/N m*scale m k := by
    unfold B
    rw [Marks.joint,mul_comm c,←mul_sub,abs_mul,abs_of_nonneg (prob_nn _)]
    rcases (on A).eq_empty_or_nonempty with n|n
    · have y : Pr A=0 := by rw [Pr,mean,pr,show univ.filter A=∅ from n];simp
      rw [y,zero_mul];exact mul_nonneg (by positivity) (scale_pos ..).le
    rw [mul_comm]
    exact mul_le_mul (remote h d d f n (fun _ v => loose_of v)) (t.cost h (by omega))
      (prob_nn _) (by positivity)
  let E := fun p => ∃ i∈touch S, A p ∧ edge i p
  have a : |jointClear A-Pr B|≤204/N m*scale m k := by
    have b : ((touch S).card:ℝ)≤51 := by exact_mod_cast (bound S).trans (by omega : 3*S.card≤51)
    have y := union_bound (u:=univ) (A:=E) (touch S) (fun p i => A p ∧ edge i p) (fun _ _ j => j)
      (fun i _ => ((t.extra (g i) (by norm_num [Marks.unit,short])).pull
        (B:=fun p => A p ∧ edge i p) (fun p v => ⟨v.1,(unit_edge p i).mpr v.2⟩)).cost h (by omega))
    refine (exceptions (E:=E) (fun p n => ⟨fun k => ⟨k.1,fun i _ => k.2 i⟩,fun k =>
      ⟨k.1,fun i j => k.2 i (fun g => n ⟨i,g,k.1,j⟩) j⟩⟩)).trans ?_
    exact y.trans ((mul_le_mul_of_nonneg_right b (scale_pos ..).le).trans_eq (by
      unfold scale;rw [pow_succ];ring))
  refine (tri a e).trans ?_
  rw [←add_mul];exact mul_le_mul_of_nonneg_right (by field_simp;norm_num) (scale_pos ..).le

end
end PetalProbability.Series
