import PetalColumns

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

theorem parity (h : i<2*n+1) : i=2*n ∨ ∃ l<n, i=2*l ∨ i=2*l+1 := by
  by_cases e : i=2*n
  · exact .inl e
  exact .inr ⟨i/2,by omega,by omega⟩

theorem left_bound (h : i<n) (a : j<2*n+1) (k : 2*i+1<(j+1)%(2*n+1))
    (l : 0≤r) (g : r≤1) : (i:ℝ)<(fan n).cross j r := by
  have e : j<2*n := by
    rcases (show j≤2*n by omega).eq_or_lt with m|m
    · rw [m,Nat.mod_self] at k;omega
    exact m
  rw [Nat.mod_eq_of_lt (by omega : j+1<2*n+1)] at k
  have b {s : ℕ} (u : 2*i<s) (v : s<2*n+1) :
      (i:ℝ)<(fan n).a s ∧ (i:ℝ)<(fan n).b s := by
    rcases parity v with rfl|⟨q,m,rfl|rfl⟩
    · rw [(axis_top n).1,(axis_top n).2]
      have t : (i:ℝ)+1 ≤ n := by exact_mod_cast h
      constructor <;> linarith
    · rw [(axis_even m).1,(axis_even m).2];constructor <;> exact_mod_cast (by omega : i<q)
    rw [(axis_odd m).1,(axis_odd m).2]
    have t : (i:ℝ)<n := by exact_mod_cast h
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) q]
  have w := order_blend l g (b (by omega) a).2 (b (s:=j+1) (by omega) (by omega)).1
  rw [stay] at w;exact w

theorem right_bound (h : i<n) (a : j<2*n+1) (k : (j+1)%(2*n+1)<2*i+1)
    (l : 0≤r) (g : r≤1) : (fan n).cross j r<(n:ℝ)+1+i := by
  rcases (show j≤2*n by omega).eq_or_lt with rfl|e
  · rw [Fan.cross,(axis_top n).2,seam_a (by omega)]
    have u := (axis_even (show 0<n by omega)).1
    norm_num at u
    rw [u]
    have b : (n:ℝ)+1/2<n+1+i := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    simpa only [stay] using order_blend l g b (show (0:ℝ)<n+1+i by positivity)
  rw [Nat.mod_eq_of_lt (by omega : j+1<2*n+1)] at k
  have b {s : ℕ} (u : s<2*i+1) :
      (fan n).a s<(n:ℝ)+1+i ∧ (fan n).b s<(n:ℝ)+1+i := by
    rcases parity (show s<2*n+1 by omega) with rfl|⟨q,m,rfl|rfl⟩
    · omega
    · rw [(axis_even m).1,(axis_even m).2]
      have t : (q:ℝ)<n := by exact_mod_cast m
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [(axis_odd m).1,(axis_odd m).2]
    have t : (q:ℝ)< i := by exact_mod_cast (by omega : q< i)
    constructor <;> linarith
  have w := order_blend l g (b (s:=j) (by omega)).2 (b k).1
  rw [stay] at w;exact w

end
end HardPetal.Petal
