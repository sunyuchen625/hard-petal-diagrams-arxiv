import DinnerModel

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {k : ℕ}

theorem correction₁ (h : 10≤m) :
    |1/(N m-1)-(1/N m+1/(N m)^2)|≤2/(N m)^3 := by
  have t := positive m
  have a : 0<N m-1 := by linarith [big h]
  rw [abs_le]
  constructor <;> field_simp <;> linarith [big h]

theorem correction₂ (h : 10≤m) :
    |1/((N m-1)*(N m-2))-1/(N m)^2|≤12/(N m)^3 := by
  have t := positive m
  have a : 0<N m-1 := by linarith [big h]
  have b : 0<N m-2 := by linarith [big h]
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith [big h]

theorem expand (h : k<n m) (g : 10≤m) :
    |quad m k-(1-k/N m)*model m k| ≤ 8*((k:ℝ)+1)^6/(N m)^3 := by
  let b := (fall k 3+fall k 4/2)/4
  let a := fall k 2/2
  have f := upper k (by decide : 2≤4)
  have v := upper k (by decide : 3≤4)
  have w := upper k le_rfl
  have a₁ : |a| ≤ ((k:ℝ)+1)^4/2 := by rw [abs_le];unfold a;constructor <;> linarith
  have b₁ : |b| ≤ 3/8*((k:ℝ)+1)^4 := by rw [abs_le];unfold b;constructor <;> linarith
  have t := positive m
  rw [model_split,quad,first_final h.le,second_final h.le]
  rw [show _ - (1-fall k 2/2*(1/N m+1/(N m)^2)+(fall k 3+fall k 4/2)/4/(N m)^2 -
      k*square k/(N m)^3) =
    -a*(1/(N m-1)-(1/N m+1/(N m)^2)) +
    b*(1/((N m-1)*(N m-2))-1/(N m)^2) +
    k*square k/(N m)^3 from ?_]
  · refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
    rw [abs_mul,abs_neg,abs_mul,abs_div ((k:ℝ)*square k) _,abs_mul,Nat.abs_cast,abs_of_pos (by positivity : 0<(N m)^3)]
    refine (add_le_add (add_le_add
      (mul_le_mul a₁ (correction₁ g) (abs_nonneg _) (by positivity))
      (mul_le_mul b₁ (correction₂ g) (abs_nonneg _) (by positivity)))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (square_le k)
        (Nat.cast_nonneg k)) (by positivity : 0≤(N m)^3))).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)]
  unfold a b
  ring

theorem amplifier (h : k<n m) : N m/(N m-k)≤(k:ℝ)+1 := by
  have t : (k:ℝ)+1≤N m := by rw [←size];exact_mod_cast h
  rw [div_le_iff₀ (by linarith : 0<N m-k)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem mass_error (h : k<n m) (g : 10≤m) :
    |mass m k-model m k|≤22*((k:ℝ)+1)^7/(N m)^3 := by
  have t : (k:ℝ)<N m := by rw [←size];exact_mod_cast h
  have u := positive m
  have v : 0<N m-k := sub_pos.mpr t
  have e : mass m k-model m k=N m/(N m-k)*
      (corr m k-(1-k/N m)*model m k) := by
    rw [mass];field_simp
  rw [e,abs_mul,abs_of_pos (by positivity : 0<N m/(N m-k))]
  have p := (abs_sub_le _ _ _).trans (add_le_add (corr_error h.le g) (expand h g))
  exact (mul_le_mul (amplifier h) p (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem model_tail (h : M m≤k) :
    |model m k| ≤ 4*((k:ℝ)+1)^7/(N m)^3 := by
  have t : (M m:ℝ)≤k := by exact_mod_cast h
  rw [msize] at t
  have u := positive m
  apply (model_le m k).trans
  rw [le_div_iff₀ (by positivity : 0<(N m)^3)]
  calc
    _ ≤ 4*((k:ℝ)+1)^4*((k:ℝ)+1)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le (by linarith) _) (by positivity)
    _ = _ := by ring

end
end PetalProbability.Dinner
