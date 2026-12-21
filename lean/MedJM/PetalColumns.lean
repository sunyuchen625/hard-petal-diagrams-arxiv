import PetalAngles

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

theorem center_bounds (n : ℕ) (l : 0≤t) (k : t≤1) :
    n-1/2 ≤ (fan n).outerX (2*n) t ∧ (fan n).outerX (2*n) t ≤ n+1/2 := by
  rw [Fan.outerX,(axis_top n).1,(axis_top n).2]
  exact ⟨lo (by linarith) l,hi (by linarith) k⟩

theorem center_z (n : ℕ) (t : ℝ) : (fan n).outerZ (2*n) t=n/2 := by
  change blend _ (((fan n).a (2*n)-n)*slope n (2*n)) (((fan n).b (2*n)-n)*slope n (2*n+1))=_
  rw [(axis_top n).1,(axis_top n).2,slope_at (by omega),slope,Nat.mod_self]
  push_cast
  unfold blend;ring

theorem sides (k : i<2*n) (t : ℝ) :
    (fan n).outerX i t=axis n i ∧ (fan n).outerZ i t=(axis n i-n)*(n-i-t) := by
  change blend _ (leftX _ _) (rightX _ _) = _ ∧
    blend _ ((leftX _ _-n)*slope _ _) ((rightX _ _-n)*slope n (i+1))=_
  rw [leftX,rightX,ite_eq_right k.ne,ite_eq_right k.ne,stay,slope_at (by omega),
    slope_at (by omega)]
  push_cast
  exact ⟨rfl,by unfold blend;ring⟩

theorem spaced (g : axis n i<axis n j) : axis n i+1≤axis n j := by
  simp only [axis,col_eq] at *
  exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_lt.mp g))

theorem ordered (h : 1≤n) : (fan n).Ordered (2*n+1) (axis n) := by
  refine ⟨by omega,axis_row n,seam_a h,seam_u h,?_⟩
  intro i j a b m t r l w c d
  have f := spaced m
  rcases (show i≤2*n by omega).eq_or_lt with rfl|v
  · have e : j<2*n := by
      rcases (show j≤2*n by omega).eq_or_lt with e|e
      · rw [e] at m; exact m.false.elim
      exact e
    rw [(sides e r).1]
    rw [middle] at f
    linarith [(center_bounds n l w).2]
  rw [(sides v t).1]
  rcases (show j≤2*n by omega).eq_or_lt with rfl|e
  · rw [middle] at f
    linarith [(center_bounds n c d).1]
  rw [(sides e r).1];exact m

theorem even_rim (h : i<n) (t : ℝ) :
    (fan n).outerX (2*i) t=i ∧
    (fan n).outerZ (2*i) t=((i:ℝ)-n)*(n-2*i-t) := by
  have g := sides (show 2*i<2*n by omega) t
  rw [axis,col_eq,col_even rfl h.le] at g
  push_cast at g
  exact g

theorem odd_rim (h : i<n) (t : ℝ) :
    (fan n).outerX (2*i+1) t=(n:ℝ)+1+i ∧
    (fan n).outerZ (2*i+1) t=(1+(i:ℝ))*(n-(2*i+1)-t) := by
  have g := sides (show 2*i+1<2*n by omega) t
  rw [axis,col_eq,col_odd rfl h] at g
  push_cast at g
  exact ⟨g.1,g.2.trans (by ring)⟩

end
end HardPetal.Petal
