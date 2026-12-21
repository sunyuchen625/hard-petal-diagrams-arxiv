import ChanceForce

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def cnt (b : Bool) (s : Config m) := (univ.filter fun i => (b,i)∈s).card
def W (b : Bool) (p : P m) := cnt b (hits p)
abbrev X (p : P m) := W false p
abbrev Y (p : P m) := W true p
def lam (b : Bool) : ℝ := if b then 1 else 2

theorem unmark (b : Bool) (i : H m) {s : Config m} (h : (b,i)∈s) :
    cnt b (s.erase (b,i))+1=cnt b s ∧ cnt (!b) (s.erase (b,i))=cnt (!b) s := by
  have v : (univ.filter fun t => (b,t)∈s.erase (b,i)) =
      (univ.filter fun t => (b,t)∈s).erase i := by ext;simp
  constructor
  · rw [cnt,cnt,v,card_erase_add_one (by simp [h])]
  simp [cnt]

theorem rate (h : 10≤m) (b : Bool) (x : H m) :
    |Pr (event (b,x))-lam b/N m| ≤ 4/(N m)^2 := by
  have z : 0<N m := by linarith [big h]
  have u := big h
  cases b
  · rw [singleU]
    simp only [lam,Bool.false_eq_true,↓reduceIte]
    have a : 0<N m-1 := by linarith
    rw [abs_le];constructor <;> field_simp <;> nlinarith
  rw [singleV]
  simp only [lam,↓reduceIte]
  have a : 0<N m-2 := by linarith
  rw [abs_le];constructor <;> field_simp <;> nlinarith

theorem avg_test {F : Config m → ℝ} (u : Test F) :
    |mean (fun p => F (hits p))| ≤ 1 :=
  (abs_avg ..).trans (le_const zero_le_one (fun _ _ => u _))

theorem cost (h : 10≤m) (b : Bool) (x : H m) {F : Config m → ℝ} (u : Test F) :
    |mean (fun p => bit (event (b,x) p)*F ((hits p).erase (b,x)))-
      lam b/N m * mean (fun p => F (hits p))| ≤ 3460/(N m)^2 := by
  have e := mul_le_mul (rate h b x) (avg_test u) (abs_nonneg _) (by positivity)
  rw [←abs_mul,sub_mul,mul_one] at e
  exact (abs_sub_le _ _ _).trans ((add_le_add (force h (b,x) u) e).trans_eq (by ring))

theorem sum_cost (h : 10≤m) (b : Bool) {F : Config m → ℝ} (u : Test F) :
    |mean (fun p => ∑ x, bit (event (b,x) p)*F ((hits p).erase (b,x)))-
      lam b * mean (fun p => F (hits p))| ≤ 3460/N m := by
  have z : 0<N m := by linarith [big h]
  have r := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) (fun x _ => cost h b x u))
  have t : N m*(3460/(N m)^2)=3460/N m := by field_simp
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,size,
    ←mul_assoc,mul_div_cancel₀ _ z.ne',t] at r
  unfold mean
  rw [sums]
  exact r

theorem marked_sum (b : Bool) (p : P m) (F : ℕ → ℕ → ℝ) :
    (∑ x, bit (event (b,x) p)*F (cnt b ((hits p).erase (b,x))+1)
      (cnt (!b) ((hits p).erase (b,x)))) =
      W b p * F (W b p) (W (!b) p) := by
  rw [show (W b p:ℝ)=((univ.filter fun i => (b,i)∈hits p).card:ℝ) from rfl,
    ←nsmul_eq_mul,←sum_const,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases a : (b,i)∈hits p
  · obtain ⟨e,t⟩ := unmark b i a
    rw [yes (hit.mp a),one_mul,e,t,ite_eq_left a]
    rfl
  rw [no (mt hit.mpr a),zero_mul,ite_eq_right a]

theorem equation_one (h : 10≤m) (b : Bool) {F : ℕ → ℕ → ℝ} (u : ∀ i j, |F i j|≤1) :
    |mean (m:=m) (fun p => lam b*F (W b p+1) (W (!b) p) -
      W b p*F (W b p) (W (!b) p))| ≤ 3460/N m := by
  have t := sum_cost h b (F:=fun s => F (cnt b s+1) (cnt (!b) s)) (fun _ => u _ _)
  simp only [marked_sum] at t
  rw [mean,sub,mul,abs_sub_comm]
  exact t

theorem equation (h : 10≤m) (b : Bool) {F : ℕ → ℕ → ℝ} {L : ℝ}
    (z : 0<L) (u : ∀ i j, |F i j|≤L) :
    |mean (m:=m) (fun p => lam b*F (W b p+1) (W (!b) p) -
      W b p*F (W b p) (W (!b) p))| ≤ L*(3460/N m) := by
  have t := equation_one h b (F:=fun i j => F i j/L)
    (fun i j => by rw [abs_div,abs_of_pos z,div_le_iff₀ z,one_mul];exact u i j)
  simp only [←mul_div_assoc,←sub_div] at t
  have eq (f : P m → ℝ) : mean (fun p => f p/L)=mean f/L := by
    simp only [div_eq_inv_mul,mean,mul]
  rw [eq,abs_div,abs_of_pos z,div_le_iff₀ z,mul_comm] at t
  exact t

end
end PetalProbability.Chance
