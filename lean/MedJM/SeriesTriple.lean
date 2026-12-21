import SeriesFalling

namespace PetalProbability.Series
open Finset Chance Local Marks
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

def active (p : P m) := univ.filter fun x => mark x p
theorem member : x∈active p ↔ mark x p := by simp [active]
def L (p : P m) : ℝ := (active p).card
def L₂ (p : P m) : ℝ := second (active p)
def L₃ (p : P m) : ℝ := falling (active p)
def multi (p : P m) := 3≤(active p).card
def anyMark (p : P m) := (active p).Nonempty

theorem bound_three (h : 20≤m) :
    mean (m:=m) L₃ ≤ 4096/(N m)^3 := by
  let F := fun (p : P m) x y z => x∈active p ∧ y∈(active p).erase x ∧
    z∈((active p).erase x).erase y
  have u (i j k : H m) : Pr (fun p => F p i j k) ≤ scale m 6 := by
    by_cases g : ∃ p, F p i j k
    · obtain ⟨_,_,r,l⟩ := g
      have d := (mem_erase.mp r).1
      have e := (mem_erase.mp l).1
      have t := (mem_erase.mp (mem_erase.mp l).2).1
      exact (le fun p v => ⟨member.mp v.1,member.mp (mem_of_mem_erase v.2.1),
        member.mp (mem_of_mem_erase (mem_of_mem_erase v.2.2))⟩).trans (third h d.symm t e)
    exact le_const (scale_pos ..).le fun p _ => by
      rw [no (fun e => g ⟨p,e⟩)];exact (scale_pos ..).le
  have v := pos m
  unfold mean L₃
  simp only [falling_eq,sums]
  exact (sum_all (fun i => sum_all (fun j => sum_all (u i j)))).trans_eq
    (by unfold scale;field_simp;norm_num)

theorem multi_cost (h : 20≤m) : Pr (m:=m) multi≤4096/(N m)^3 := by
  refine (mono ?_).trans (bound_three h)
  intro p _
  by_cases e : multi p
  · rw [yes e];exact (falling_large e).2.2
  rw [no e];exact falling_nn _

theorem first_eq (m : ℕ) :
    mean (m:=m) (fun p => bit (clear p)*L p)=incidence m := by
  unfold mean L
  simp only [as_sum,mul_sum,sums]
  exact sum_congr rfl fun i _ => same fun p _ => by
    rw [and_mul,member,and_comm]

theorem second_eq (m : ℕ) :
    mean (m:=m) (fun p => bit (clear p)*L₂ p)=overlap m := by
  have u (p : P m) :
      bit (clear p)*L₂ p=∑ x, ∑ y, bit (clear p ∧ (x∈active p ∧ y∈(active p).erase x)) := by
    unfold L₂ second
    rw [spread,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [as_sum,mul_sum,mul_sum]
    simp only [and_mul]
  unfold mean overlap
  simp only [u,sums]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold cross
  split
  · next e => subst y;simp [avg]
  next e =>
    refine same fun p _ => ?_
    rw [mem_erase,and_iff_right (Ne.symm e),member,member]
    exact congrArg bit (propext and_comm)

end
end PetalProbability.Series
