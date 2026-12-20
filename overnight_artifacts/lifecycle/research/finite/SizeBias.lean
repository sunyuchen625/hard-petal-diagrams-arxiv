import SplitSlot

/-! Derive the size-bias identity by finite sums. The reverse
orientation has the same distribution of counts, by a full reflection. -/
namespace PetalProbability.Switch
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem endpoints_sum (f : ℕ → ℝ) :
    (∑ p ∈ sector (last m), f (count p)) =
      ∑ p ∈ sector (1:Height m), f (count p) := by
  refine Eq.trans ?_ (transport (idx m).2.1 (fun p => f (count p)))
  exact sum_congr rfl fun p _ => congrArg f (endpoint p (Or.inr rfl)).symm

theorem up_sum (r s : Height m) (f : ℕ → ℝ) :
    (∑ p : Cycle m, (up (p r) (p (r+s)):ℝ) * f (count p)) =
      ∑ p ∈ sector s, f (count p) := by
  let shift : Equiv.Perm (Cycle m) :=
    Equiv.equivCongr (Equiv.addLeft r).symm (Equiv.refl _)
  calc
    _ = ∑ p ∈ univ.filter (fun p : Cycle m => p (r+s)=p r+1), f (count p) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      split <;> simp_all [up]
    _ = _ := by
      refine sum_equiv shift ?_ ?_
      · intro p
        rw [mem_filter,in_sector]
        change (_ ∧ _) ↔ p (r+s)=p (r+0)+1
        simp
      · intro p _
        exact congrArg f (rotate p r).symm

theorem local_sum (i : Height m) (f : ℕ → ℝ) :
    (∑ p : Cycle m, (edge p i:ℝ)*f (count p)) =
      2*∑ p ∈ sector (1:Height m), f (count p) := by
  have back:=up_sum (i+1) (last m) f
  rw [add_assoc,show (1:Height m)+last m=0 by rw [add_comm,last_next],add_zero,
      endpoints_sum] at back
  simp only [edge,touch,Nat.cast_add,add_mul,sum_add_distrib,up_sum i 1 f,back,two_mul]

theorem count_sum (f : ℕ → ℝ) :
    (∑ p : Cycle m, (count p:ℝ)*f (count p)) =
      (2*(m:ℝ)+5)*(2*∑ p ∈ sector (1:Height m), f (count p)) := by
  simp only [count,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  have loc:=fun (i : Height m) => local_sum i f
  unfold count at loc
  simp_rw [loc]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  rfl

def rate (m : ℕ) : ℝ := 2*(2*(m:ℝ)+5)/(2*(m:ℝ)+4)

theorem size_bias (f : ℕ → ℝ) :
    (∑ p : Cycle m, (count p:ℝ)*f (count p)) =
      rate m * ∑ p : Cycle m, f (count (after p)) := by
  rw [count_sum,after_sum,rate]
  field_simp

theorem rate_bounds (m : ℕ) (hm : 2≤m) : 2≤rate m ∧ rate m≤9/4 := by
  have t : (2:ℝ)≤m := by exact_mod_cast hm
  unfold rate
  constructor <;> field_simp <;> linarith

end
end PetalProbability.Switch
#print axioms PetalProbability.Switch.count_sum
#print axioms PetalProbability.Switch.size_bias
