import CoverProbability

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def N (m : ℕ) := 2*(m:ℝ)+5
abbrev H := Height
abbrev P := Cycle
theorem size (m : ℕ) : (Fintype.card (H m):ℝ) = N m := by
  simp [H,Height,N]

theorem big (h : 10≤m) : 25 ≤ N m := by
  unfold N
  have : (10:ℝ)≤m := by exact_mod_cast h
  linarith

def bit (p : Prop) : ℝ := if p then 1 else 0
@[simp] theorem yes {p : Prop} (h : p) : bit p=1 := ite_eq_left h
@[simp] theorem no {p : Prop} (h : ¬p) : bit p=0 := ite_eq_right h
theorem nn (p : Prop) : 0≤bit p := by unfold bit;split <;> norm_num
theorem small (p : Prop) : bit p≤1 := by unfold bit;split <;> norm_num
theorem and_mul (p q : Prop) : bit p * bit q=bit (p ∧ q) := by by_cases t : p <;> simp [t]

section
variable {α β : Type} {s t : Finset α} {f g : α → ℝ} {x y : ℝ}

def avg (s : Finset α) (f : α → ℝ) : ℝ := (∑ p ∈ s, f p)/s.card

theorem factor (s : Finset α) (f : α → ℝ) :
    s.card*avg s f=∑ p ∈ s, f p := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp
  have t : (0:ℝ)<s.card := by exact_mod_cast card_pos.mpr h
  unfold avg
  field_simp

theorem mono (h : ∀ p ∈ s, f p ≤ g p) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem same (h : ∀ p ∈ s, f p = g p) : avg s f=avg s g :=
  congrArg (·/(s.card:ℝ)) (sum_congr rfl h)

theorem const (h : s.Nonempty) (x : ℝ) : avg s (fun _ => x)=x := by
  have t : (0:ℝ)<s.card := by exact_mod_cast card_pos.mpr h
  rw [avg,sum_const,nsmul_eq_mul];field_simp

theorem le_const (hx : 0≤x) (h : ∀ p ∈ s, f p ≤ x) : avg s f≤x := by
  rcases s.eq_empty_or_nonempty with rfl|v
  · simpa [avg]
  exact (mono h).trans_eq (const v x)

theorem lower (h : ∀ p ∈ s, 0 ≤ f p) : 0≤avg s f :=
  div_nonneg (sum_nonneg h) (by positivity)

theorem abs_avg (s : Finset α) (f : α → ℝ) : |avg s f| ≤ avg s (fun p => |f p|) := by
  simp only [avg,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem mul (s : Finset α) (x : ℝ) (f : α → ℝ) :
    avg s (fun p => x*f p)=x*avg s f := by rw [avg,avg,←mul_sum,mul_div_assoc]

theorem add (s : Finset α) (f g : α → ℝ) :
    avg s (fun p => f p+g p)=avg s f+avg s g := by
  simp only [avg,sum_add_distrib,add_div]

theorem sub (s : Finset α) (f g : α → ℝ) :
    avg s (fun p => f p-g p)=avg s f-avg s g := by
  simp only [avg,sum_sub_distrib,sub_div]

theorem sums (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg s (fun p => ∑ i ∈ t, f p i) = ∑ i ∈ t, avg s (fun p => f p i) := by
  simp only [avg,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

theorem pr (s : Finset α) (A : α → Prop) :
    avg s (fun p => bit (A p)) = ((s.filter A).card:ℝ)/s.card := by
  simp [avg,bit]

theorem restrict (s : Finset α) (A : α → Prop) (f : α → ℝ) :
    avg s (fun p => bit (A p)*f p)=avg s (fun p => bit (A p))*avg (s.filter A) f := by
  rw [pr, div_mul_eq_mul_div, factor, avg]
  simp only [bit,ite_mul,one_mul,zero_mul,sum_filter]

theorem partition [Fintype β] (s : Finset α) (k : α → β) (f : α → ℝ) :
    avg s (fun p => avg (s.filter fun q => k q=k p) f)=avg s f := by
  unfold avg
  congr 1
  rw [←sum_fiberwise s k,←sum_fiberwise s k f]
  apply sum_congr rfl
  intro b _
  refine Eq.trans ?_ (factor (s.filter fun q => k q=b) f)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro p h
  rw [(mem_filter.mp h).2]
  rfl
end

end
end PetalProbability.Chance
