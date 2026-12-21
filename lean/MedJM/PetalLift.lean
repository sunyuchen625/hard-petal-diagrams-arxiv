import PetalSides

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

theorem indices (h : j<2*n+1) (s : Row (2*n+1) y) :
    y (j+1)=y ((j+1)%(2*n+1)) := by
  rcases (show j+1≤2*n+1 from h).eq_or_lt with b|b
  · rw [b,Nat.mod_self,s.seam]
  rw [Nat.mod_eq_of_lt b]

theorem upper (x d : ℝ) (a : (n:ℝ)-1/2≤x) (b : x≤(n:ℝ)+1/2)
    (c : -(n:ℝ)<d) (e : d<(n:ℝ)) : (x-n)*d<n/2 := by
  rcases le_total 0 d with g|g
  · linarith [mul_le_mul_of_nonneg_right b g]
  linarith [mul_le_mul_of_nonpos_right a g]

theorem above (s : Row (2*n+1) y) : (fan n).Above (2*n+1) y := by
  intro i j a b u v t r h g l m e
  have w := indices b s
  have k : (j+1)%(2*n+1)≠i := by intro d;exact u (by rw [w,d])
  have z : (j+1)%(2*n+1)≠(i+1)%(2*n+1) := by
    intro d;exact v (by rw [w,d,←indices a s])
  have f := Nat.mod_lt (j+1) (by omega : 0<2*n+1)
  rw [tilted,←e]
  rcases parity a with rfl|⟨q,o,rfl|rfl⟩
  · rw [Nat.mod_self] at z
    rw [center_z]
    have d : (0:ℝ)<((j+1)%(2*n+1):ℕ) := by exact_mod_cast (by omega : 0<(j+1)%(2*n+1))
    have p : (((j+1)%(2*n+1) : ℕ):ℝ)<2*n := by
      exact_mod_cast (by omega : (j+1)%(2*n+1)<2*n)
    have r := center_bounds n h.le g.le
    exact upper _ _ r.1 r.2 (by unfold slope;linarith) (by unfold slope;linarith)
  · obtain ⟨c,d⟩ := even_rim o t
    rw [Nat.mod_eq_of_lt (by omega : 2*q+1<2*n+1)] at z
    have p : (j+1)%(2*n+1)≤2*q+1 := by
      by_contra! q'
      exact (left_bound o b q' l m).ne (e.symm.trans c).symm
    have w : (((j+1)%(2*n+1):ℕ):ℝ)<2*q := by
      exact_mod_cast (by omega : (j+1)%(2*n+1)<2*q)
    rw [c,d]
    exact mul_lt_mul_of_neg_left (by unfold slope;linarith)
      (sub_neg.mpr (by exact_mod_cast o))
  obtain ⟨c,d⟩ := odd_rim o t
  rw [Nat.mod_eq_of_lt (by omega : 2*q+1+1<2*n+1)] at z
  have p : 2*q+1≤(j+1)%(2*n+1) := by
    by_contra! q'
    exact (right_bound o b q' l m).ne (e.symm.trans c)
  have w : (2:ℝ)*q+1+1<(((j+1)%(2*n+1):ℕ):ℝ) := by
    exact_mod_cast (by omega : 2*q+1+1<(j+1)%(2*n+1))
  rw [c,d,show (n:ℝ)+1+q-n=1+q by ring]
  exact mul_lt_mul_of_pos_left (by unfold slope;linarith) (by positivity)

theorem petal_iso {p : Word} (v : IsPetalWord p) (h : 1≤n) (e : p.length=2*n+1) :
    Iso (diagram p) ((fan n).shape (2*n+1) (Board.heights p)) := by
  rw [normal (by omega),lattice,e]
  have s := row_height v
  rw [e] at s
  exact Fan.ambient (ordered h) s (above s)

end
end HardPetal.Petal
