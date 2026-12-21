import CutFormer

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

/-- Counterclockwise consecutive rays at the common crossing. An
unoriented line through the origin misses the open sector exactly
when the two boundary vectors lie strictly on the same side of it
(unless this is one of the two distinguished lines). -/
structure Neighbors (n : ℕ) (L R : ℕ → Petal.Plane) : Prop where
  opposite : ∀ i<2*n+1, ∃ c : ℝ, 0<c ∧ R i=(-c) • L ((i+1)%(2*n+1))
  positive : ∀ i<2*n+1, 0<det (L i) (R i)
  sector : ∀ i<2*n+1, ∀ j<2*n+1, j≠i → j≠(i+1)%(2*n+1) →
    0<det (L i) (L j)*det (R i) (L j)

/-- Alternately reverse the lines to put them in one half-turn. -/
def sign (i : ℕ) : ℝ := if i%2=0 then 1 else -1
def signed (L : ℕ → Petal.Plane) (i : ℕ) := sign i • L i

theorem sign_sq (i : ℕ) : sign i*sign i=1 := by unfold sign;split <;> norm_num
theorem flip_sign (i : ℕ) : sign (i+1) = -sign i := by
  unfold sign
  split <;> split <;> first | omega | norm_num

theorem det_mul (P Q : Petal.Plane) (r s : ℝ) :
    det (r • P) (s • Q) = r*s*det P Q := by simp [det];ring

theorem det_swap (P Q : Petal.Plane) : det P Q = -det Q P := by unfold det;ring

variable {L R : ℕ → Petal.Plane}

theorem adjacent (g : Neighbors n L R) (a : i<2*n) :
    0<det (signed L i) (signed L (i+1)) := by
  obtain ⟨c,h,e⟩ := g.opposite i (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at e
  have f := g.positive i (by omega)
  rw [e,show det (L i) (-c • L (i+1)) = -c*det (L i) (L (i+1)) by simp [det];ring] at f
  rw [signed,signed,det_mul,flip_sign,mul_neg,sign_sq]
  exact mul_pos_of_neg_of_neg (by norm_num) (neg_of_mul_pos_right f (by linarith))

theorem propagate (g : Neighbors n L R) (a : i+1<j) (b : j<2*n+1)
    (k : 0<det (signed L (i+1)) (signed L j)) :
    0<det (signed L i) (signed L j) := by
  have l := g.sector i (by omega) j b (by omega) (by rw [Nat.mod_eq_of_lt (by omega)];omega)
  obtain ⟨c,h,e⟩ := g.opposite i (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at e
  rw [e,show det (-c • L (i+1)) (L j) = -c*det (L (i+1)) (L j) by simp [det];ring] at l
  have z : 0< det (signed L i) (signed L j) * det (signed L (i+1)) (signed L j) := by
    have w : 0< -(det (L i) (L j)*det (L (i+1)) (L j)) := by
      apply pos_of_mul_pos_right _ h.le
      convert l using 1
      ring
    rw [signed,signed,signed,det_mul,det_mul,flip_sign]
    convert mul_pos (mul_pos (show 0<sign i * sign i by rw [sign_sq];norm_num)
        (show 0<sign j * sign j by rw [sign_sq];norm_num)) w using 1
    ring
  exact pos_of_mul_pos_left z k.le

theorem Neighbors.order {i j : ℕ} (g : Neighbors n L R) (a : i<j) (b : j<2*n+1) :
    0<det (signed L i) (signed L j) := by
  rcases (show i+1≤j by omega).eq_or_lt with e|e
  · rw [←e];exact adjacent g (by omega)
  exact propagate g e b (g.order e b)
termination_by j-i


end
end HardPetal.Petal.Fill.Star
