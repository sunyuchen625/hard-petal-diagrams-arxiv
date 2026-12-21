import FrequencyFull

namespace PetalProbability.Frequency
open Finset Chance Dinner Events PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

def prize {m : ℕ} (S : Finset (H m)) : ℤ :=
  if S.card=n m then -2 else
  (-1:ℤ)^S.card * ((M m-S.card).factorial:ℤ)*2^(S.card-(runs S).card)
def bound (m : ℕ) : ℤ := ∑ s∈(univ : Finset (H m)).powerset, prize s

theorem factor_runs (S : Finset (H m)) :
    (2:ℝ)^(S.card-(runs S).card)=2^S.card*(1/2:ℝ)^(runs S).card := by
  have u : (runs S).card≤S.card := card_filter_le ..
  rw [div_pow,one_pow,←div_eq_mul_one_div,pow_sub₀ _ (by norm_num : (2:ℝ)≠0) u,div_eq_mul_inv]

theorem subtotal {k : ℕ} (t : k<n m) :
    ((M m).factorial:ℝ)*alt m k=∑ S∈arrays m k, (prize S:ℝ) := by
  rw [alt,moments,←mul_assoc,mul_sum]
  apply sum_congr rfl
  intro S a
  have b := member.mp a
  subst k
  have g : S.card≤M m := by unfold M; unfold n at t;omega
  rw [prize,ite_eq_right t.ne]
  push_cast
  rw [factor_runs,←exact_probability S t,←Nat.factorial_mul_descFactorial g,Nat.cast_mul]
  ring

theorem final_term (m : ℕ) :
    ((M m).factorial:ℝ)*alt m (n m)≤∑ S∈arrays m (n m), (prize S:ℝ) := by
  have u : arrays m (n m)={(univ : Finset (H m))} := by
    ext S
    rw [member,mem_singleton,←card_eq_iff_eq_univ,Fintype.card_fin]
  have e : (-1:ℝ)^(n m)= -1 := by rw [n,pow_add,pow_mul];norm_num
  have t : (2:ℝ)≤(count (m:=m) fullRows:ℝ) := by exact_mod_cast full_lower m
  rw [total] at t
  rw [u,sum_singleton,prize,card_univ,Fintype.card_fin,ite_eq_left (by rfl),alt,e,full_mass]
  push_cast
  linarith

theorem upper (m : ℕ) : (count (m:=m) A:ℤ)≤bound m := by
  have j : HasSum (alt m) (∑ k∈range (n m+1), alt m k) :=
    hasSum_sum_of_ne_finset_zero (fun k a => by
      have := mt mem_range.mpr a
      simp [alt,vanish (show n m<k by omega)])
  have h := (exact_sum m).unique j
  change prob _=_ at h
  suffices t : (count (m:=m) A:ℝ)≤(bound m:ℝ) by exact_mod_cast t
  rw [total,h,mul_sum,bound,sum_powerset,card_univ,Fintype.card_fin]
  push_cast
  refine sum_le_sum ?_
  intro k a
  have z : k≤n m := Nat.le_of_lt_succ (mem_range.mp a)
  rcases z.eq_or_lt with rfl|t
  · exact final_term _
  exact (subtotal t).le

end
end PetalProbability.Frequency
