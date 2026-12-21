import PetalLift

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

/-- Project along the height axis. The ordered coordinates (z,x,y)
give the ambient orientation, and the common crossing is at zero. -/
abbrev Plane := ℝ × ℝ
def proj (n : ℕ) (p : V) : Plane := (p.2.2,p.1-n)
def tip (n i : ℕ) (t : ℝ) : Plane :=
  ((fan n).outerZ i t,(fan n).outerX i t-n)
def ray (n i : ℕ) (r t : ℝ) : Plane := (r*(tip n i t).1,r*(tip n i t).2)
def sector (n i : ℕ) : Set Plane := {p | ∃ r ∈ Icc (0:ℝ) 1, ∃ t∈Icc (0:ℝ) 1, p=ray n i r t}

theorem left_ray (h : i<n) (r t : ℝ) :
    ray n (2*i) r t=(r*(i-n)*(n-2*i-t),r*(i-n)) := by
  rw [ray,tip,(even_rim h t).1,(even_rim h t).2];simp [mul_assoc]
theorem right_ray (h : i<n) (r t : ℝ) :
    ray n (2*i+1) r t=(r*(1+i)*(n-(2*i+1)-t),r*(1+i)) := by
  rw [ray,tip,(odd_rim h t).1,(odd_rim h t).2]
  simp [show (n:ℝ)+1+i-n=1+i by ring,mul_assoc]
theorem top_ray (n : ℕ) (r t : ℝ) :
    ray n (2*n) r t=(r*(n/2),r*(t-1/2)) := by
  rw [ray,tip,center_z,Fan.outerX,(axis_top n).1,(axis_top n).2]
  simp only [Prod.mk.injEq,true_and];unfold blend;ring

theorem cap_high (n : ℕ) (k : 0≤r) (l : 0≤t) (g : t≤1) :
    n*|(ray n (2*n) r t).2| ≤ (ray n (2*n) r t).1 := by
  rw [top_ray];dsimp
  have a : |t-1/2|≤(1:ℝ)/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_of_nonneg k]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a k)
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem cap_low (h : i<2*n) (k : 0<r) (l : 0≤t) (g : t≤1) :
    (ray n i r t).1 < n*|(ray n i r t).2| := by
  rcases parity (show i<2*n+1 by omega) with rfl|⟨q,m,rfl|rfl⟩
  · omega
  · rw [left_ray m];dsimp
    have b : (q:ℝ)+1≤n := by exact_mod_cast m
    have c : r*(q-n)<0 := mul_neg_of_pos_of_neg k (by linarith)
    rw [abs_of_neg c,mul_neg,←neg_mul,mul_comm (-(n:ℝ))]
    exact mul_lt_mul_of_neg_left (by linarith) c
  rw [right_ray m];dsimp
  rw [abs_of_pos (by positivity),mul_comm (n:ℝ)]
  exact mul_lt_mul_of_pos_left (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by positivity)

end
end HardPetal.Petal
