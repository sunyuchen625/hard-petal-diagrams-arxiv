import SeriesTools

namespace PetalProbability.Series
open Finset Chance Local Marks
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

theorem next_slot (h : 20≤m) (d : S.card≤12) (f : Free s S)
    (n : s.Nonempty) (zS : z∈S) (k : a∉S) (l : b∉S) (e : a≠b) :
    |N m*avg s (fun p => bit (pair z a b p))-1|≤100/N m := by
  have u := pos m
  have v := expose (grow f a) (x:=b) (by simp [l,e.symm])
    (fun p t => bit (pairedPos (p z) (p a) t))
    (fun p q w => by rw [w _ (mem_insert_of_mem zS),w a (by simp)])
  rw [card_insert_of_notMem k,Nat.cast_add,Nat.cast_one] at v
  let X := fun p => ∑ i∈(insert a S)ᶜ, bit (pair z a i p)
  let Y := fun p => ∑ i∈S, bit (adj a i p)
  let F := fun p => bit (pair z a b p)
  change (N m-(S.card+1))*avg s F=avg s X at v
  have y : avg s Y≤48/N m := by
    have t : (S.card:ℝ)≤12 := by exact_mod_cast d
    unfold Y
    rw [sums]
    refine (sum_bound (r:=4/N m) (fun i g => near_many h f (by omega) k
      (show a≠i by rintro rfl;contradiction))).trans ?_
    field_simp;linarith
  have g : avg s X≤1 ∧ 1≤avg s X+avg s Y := by
    have t (p : P m) : (∑ i, bit (pair z a i p))=1 := by
      simpa only [compl_empty] using pair_one p (S:=∅)
        (show a≠z by rintro rfl;contradiction) (fun _ _ => notMem_empty _)
    constructor
    · exact le_const (by norm_num) fun p _ =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nn _)).trans_eq (t p)
    rw [←Chance.add,←const n 1]
    apply mono
    intro p _
    rw [←t p,←sum_add_sum_compl (insert a S),sum_insert k,add_comm (X p)]
    have j : ¬pair z a a p := fun r => (mate_ne r).1 rfl
    rw [no j,zero_add]
    exact add_le_add (sum_le_sum (fun _ _ => bit_le pair_near)) le_rfl
  have b₁ : avg s F≤4/N m := (mono (f:=F) (fun _ _ => bit_le pair_near)).trans
    (near_many h f (by omega) k e)
  have b₂ : 0≤avg s F := lower (fun _ _ => nn _)
  have b₃ : (S.card:ℝ)≤12 := by exact_mod_cast d
  have o := mul_le_mul_of_nonneg_right (add_le_add_left b₃ 1) b₂
  change |N m*avg s F-1|≤100/N m
  rw [abs_le]
  simp only [div_eq_mul_inv] at y b₁ ⊢
  constructor <;> nlinarith [inv_pos.mpr u,Nat.cast_nonneg (α:=ℝ) S.card]

theorem append_slot (h : 20≤m) (d : S.card≤12) {A : P m → Prop} (f : Free (on A) S)
    (zS : z∈S) (k : a∉S) (l : b∉S) (e : a≠b) :
    |Pr (fun p => A p ∧ pair z a b p)-Pr A/N m|≤100/(N m)^2*Pr A := by
  have t := pos m
  rw [Marks.joint,div_eq_mul_inv,←mul_sub,abs_mul,abs_of_nonneg (prob_nn _)]
  rcases (on A).eq_empty_or_nonempty with n|n
  · have y : Pr A=0 := by rw [Pr,mean,pr,show univ.filter A=∅ from n];simp
    rw [y,zero_mul,mul_zero]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (prob_nn _)
  rw [show 100/(N m)^2=(100/N m)/N m by ring,le_div_iff₀ t,
      ←abs_of_pos t,←abs_mul]
  rw [abs_of_pos t,sub_mul,inv_mul_cancel₀ t.ne',mul_comm]
  exact next_slot h d f n zS k l e

theorem next_error {A : P m → Prop} (h : 20≤m) (d : S.card≤12) (f : Free (on A) S)
    (zS : z∈S) (k : a∉S) (l : b∉S) (e : a≠b) {r : ℕ} {K R : ℝ}
    (g : Pr A ≤ R/(N m)^r) (w : |Pr A-1/(N m)^r| ≤ K/(N m)^(r+1)) :
    |Pr (fun p => A p ∧ pair z a b p)-1/(N m)^(r+1)| ≤ (100*R+K)/(N m)^(r+2) := by
  have t := pos m
  have o := append_slot h d f zS k l e
  have v := div_le_div_of_nonneg_right w t.le
  rw [←abs_of_pos t,←abs_div,sub_div] at v
  rw [abs_of_pos t,show 1/(N m)^r/N m=1/(N m)^(r+1) by rw [pow_succ];ring] at v
  exact (tri (o.trans (mul_le_mul_of_nonneg_left g (by positivity))) v).trans_eq
    (by simp only [pow_succ];ring)

end
end PetalProbability.Series
