import ChanceFree

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {s : Panel m} {S : Finset (H m)} {x y z : H m}

theorem grow (h : Free s S) (y : H m) : Free s (insert y S) :=
  Reads.subset h (subset_insert _ _)

theorem pin_le (h : 10≤m) (g : Free s S) (d : S.card≤10) (a : x ∉ S) (y : H m) :
    avg s (fun p => bit (p x=y)) ≤ 2/N m := by
  simpa using expose_le h g d a (fun _ z => z=y) (fun _ _ _ => rfl) 1 zero_le_one
    (by
      intro p _
      calc
        _ ≤ ∑ i, bit (p i=y) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nn _)
        _ = ∑ i : H m, bit (i=y) := Equiv.sum_comp p (fun i => bit (i=y))
        _ = 1 := by
          rw [sum_eq_single_of_mem y (mem_univ _) (fun i _ k => no k)]
          exact yes rfl)

def near (x y : H m) : Prop := y=x+1 ∨ x=y+1

theorem near_symm (x y : H m) : near x y ↔ near y x := or_comm

theorem apart (x : H m) : x+1≠x :=
  fun e => (Switch.idx m).1 (add_left_cancel (e.trans (add_zero _).symm))

theorem no_near (x : H m) : ¬near x x :=
  fun t => (apart x) (t.elim Eq.symm Eq.symm)

theorem count_near (x : H m) : ∑ t : H m, bit (near x t) = 2 := by
  have form (t : H m) : bit (near x t)=bit (t=x+1)+bit (t=x-1) := by
    have k : x+1 ≠ x-1 := fun h => Switch.two x ((eq_sub_iff_add_eq.mp h))
    unfold near
    rw [eq_comm (a:=x) (b:=t+1),←eq_sub_iff_add_eq]
    by_cases a : t=x+1
    · simp [a,k]
    by_cases b : t=x-1
    · simp [b,k.symm]
    simp [a,b]
  simp_rw [form]
  have z (y : H m) : ∑ i, bit (i=y) = 1 := by
    rw [sum_eq_single_of_mem y (mem_univ _) (fun i _ k => no k)]
    exact yes rfl
  rw [sum_add_distrib,z,z]
  norm_num

theorem near_le (h : 10≤m) (g : Free s S) (d : S.card≤9) (a : x ∉ S) (b : x≠y) :
    avg s (fun p => bit (near (p x) (p y))) ≤ 4/N m := by
  have u := card_insert_le y S
  suffices avg s (fun p => bit (near (p x) (p y))) ≤ 2*2/N m by norm_num at this;exact this
  refine expose_le h (grow g y) (by omega) (by simp [a,b]) (fun p z => near z (p y))
    (fun p q k => by dsimp only; rw [k y (by simp)]) 2 (by norm_num) ?_
  intro p _
  calc
    _ ≤ ∑ i, bit (near (p i) (p y)) := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => nn _)
    _ = 2 := by
      simp_rw [near_symm _ (p y)]
      exact (Equiv.sum_comp p (fun z => bit (near (p y) z))).trans (count_near _)

theorem count_one (p : P m) (x : H m) :
    (∑ i ∈ ({x} : Finset (H m))ᶜ, bit (near (p x) (p i))) = 2 := by
  have t := (Equiv.sum_comp p (fun z => bit (near (p x) z))).trans (count_near _)
  rw [←sum_add_sum_compl ({x} : Finset (H m))] at t
  simpa [no_near] using t

end
end PetalProbability.Chance
