import FlowOnce

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem distant (h : 20≤m) (a : far x y) :
    Pr (fun p => out x p ∧ out y p) ≤ 16*scale m 6 := by
  let V := options ×ˢ options
  let F := fun p (t : ℕ × ℕ) => added x t.1 p ∧ added y t.2 p
  have k (p : P m) (_ : p∈univ) (e : out x p ∧ out y p) : ∃ t∈V, F p t := by
    obtain ⟨⟨u,i,b,k⟩,l,j,t,g⟩ := e
    exact ⟨(i,j),mem_product.mpr ⟨b,t⟩,⟨u,k⟩,l,g⟩
  have b (t) (v : t∈V) : Pr (fun p => F p t) ≤ scale m 6 := by
    obtain ⟨s,r⟩ := mem_product.mp v
    have d : Disjoint (records x t.1) (records y t.2) := disjoint_left.mpr
      fun _ f l => disjoint_left.mp a (contained s f) (contained r l)
    exact ((extra_data h x s).and (extra_data h y r) d).cost h (by decide)
  exact (union_bound V F k b).trans_eq (by rw [show V.card=16 by rw [card_product,four]];norm_num)

def test (x : H m) (p : P m) := out x p ∧ clear p
theorem twice_line (h : 20≤m) (x : H m) :
    ∑ y∈univ.erase x, Pr (fun p => test x p ∧ test y p) ≤ 80000/(N m)^4 := by
  let F := fun y => Pr (fun p => test x p ∧ test y p)
  have v (i) : 0≤F i := prob_nn _
  let W := (close x).erase x
  have g : (W.card:ℝ)≤49 := by
    exact_mod_cast (card_le_card (erase_subset x (close x))).trans (close_count x)
  have e : ∑ y∈W, F y≤49*scale m 4 := by
    refine (sum_bound (t:=W) (F:=F) (r:=scale m 4) ?_).trans
      (mul_le_mul_of_nonneg_right g (scale_pos ..).le)
    exact fun y l => (Series.le (fun _ t => ⟨t.1.1.1,t.2.1.1⟩)).trans
      (Marks.together h (mem_erase.mp l).1.symm)
  have t := pos m
  have d : ∑ y∈(close x)ᶜ, F y ≤ N m*(16*scale m 6) := by
    have w : (((close x)ᶜ.card:ℕ):ℝ)≤N m := (Nat.cast_le.mpr (card_le_univ _)).trans_eq (size m)
    refine (sum_bound (t:=(close x)ᶜ) (F:=F) (r:=16*scale m 6) ?_).trans
      (mul_le_mul_of_nonneg_right w (mul_nonneg (by norm_num) (scale_pos ..).le))
    exact fun y l => (Series.le (fun _ a => ⟨a.1.1,a.2.1⟩)).trans
      (distant h (by by_contra k;exact mem_compl.mp l (near_iff.mpr k)))
  have g : univ.erase x⊆W∪(close x)ᶜ := fun i r => by
    by_cases k : i∈close x
    · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp r).1,k⟩)
    exact mem_union_right _ (mem_compl.mpr k)
  refine (sum_le_sum_of_subset_of_nonneg (f:=F) g (fun _ _ _ => v _)).trans ?_
  rw [sum_union (disjoint_left.mpr (fun _ k l => mem_compl.mp l (mem_of_mem_erase k)))]
  exact (add_le_add e d).trans (by unfold scale;field_simp;linarith [big (show 10≤m by omega)])

theorem duplicates (h : 20≤m) :
    |Pr (m:=m) immediate-∑ x : H m, jointClear (out x)|≤80000/(N m)^3 := by
  have a (p : P m) : immediate p↔∃ i∈univ, test i p := by
    simp [immediate,test,and_comm]
  refine (cost_union test a).trans ?_
  unfold pairs mean
  simp only [sums]
  rw [Subsingleton.elim (show DecidableEq (H m) from fun a b => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (H m))]
  have := pos m
  exact (sum_all (twice_line h)).trans_eq (show N m*(80000/(N m)^4)=80000/(N m)^3 by field_simp)

end
end PetalProbability.Flow
