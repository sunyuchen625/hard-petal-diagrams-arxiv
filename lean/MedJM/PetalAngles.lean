import PetalHeight

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

/-- Horizontal cut through the middle column. In (x,z) coordinates
all crossing branches have the same center (n,0). -/
def axis (n i : ℕ) := cols (2*n+1) i
def leftX (n i : ℕ) := if i=2*n then (n:ℝ)-1/2 else axis n i
def rightX (n i : ℕ) := if i=2*n then (n:ℝ)+1/2 else axis n i
def slope (n i : ℕ) : ℝ := n - ((i%(2*n+1) : ℕ) : ℝ)

def fan (n : ℕ) : Fan where
  a := leftX n
  b := rightX n
  u := fun i => (leftX n i-n)*slope n i
  v := fun i => (rightX n i-n)*slope n (i+1)

theorem axis_row (n : ℕ) : Row (2*n+1) (axis n) := row_col (by omega)
theorem seam_a (h : 1≤n) : (fan n).a (2*n+1)=(fan n).a 0 := by
  change leftX n _ = leftX n _
  rw [leftX,leftX,ite_eq_right (by omega),ite_eq_right (by omega),(axis_row n).seam]
theorem seam_u (h : 1≤n) : (fan n).u (2*n+1)=(fan n).u 0 := by
  change ((fan n).a (2*n+1)-n)*slope n (2*n+1)=((fan n).a 0-n)*slope n 0
  rw [seam_a h];simp [slope]
theorem middle (n : ℕ) : axis n (2*n)=n := by rw [axis,col_eq,col_even rfl le_rfl]

theorem axis_even (h : i<n) :
    (fan n).a (2*i)=i ∧ (fan n).b (2*i)=i := by
  simp only [fan,leftX,rightX,ite_eq_right (by omega : 2*i≠2*n),axis,col_eq,col_even rfl h.le]
  trivial
theorem axis_odd (h : i<n) :
    (fan n).a (2*i+1)=(n:ℝ)+1+i ∧ (fan n).b (2*i+1)=(n:ℝ)+1+i := by
  simp only [fan,leftX,rightX,ite_eq_right (by omega : 2*i+1≠2*n),axis,col_eq,col_odd rfl h]
  push_cast
  exact ⟨rfl,rfl⟩
theorem axis_top (n : ℕ) :
    (fan n).a (2*n)=(n:ℝ)-1/2 ∧ (fan n).b (2*n)=(n:ℝ)+1/2 := by simp [fan,leftX,rightX]

theorem slope_at (h : i<2*n+1) : slope n i=(n:ℝ)-i := by
  rw [slope,Nat.mod_eq_of_lt h]

theorem tilted (n i : ℕ) (t : ℝ) :
    (fan n).level i t=((fan n).cross i t-n)*slope n (i+1) := by
  simp only [Fan.level,Fan.cross,fan,blend];ring

end
end HardPetal.Petal
