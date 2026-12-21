import BoardThirds

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

def crossAt (m n t : ℝ) := blend (max 0 (min 1 (t-1))) m n
def trench (t : ℝ) :=
  if t≤1 then -t else if 2≤t then t-3 else -1-peak (3*(t-1))

def middle (u v m n : ℝ) := channel u v m n (atStep u v 1) (atStep u v 2)
def upper (u v m n : ℝ) :=
  (arc (u,m,1) (atStep u v 1,m,1) ∪ arc (v,n,1) (atStep u v 2,n,1)) ∪
  slope3 (atStep u v 1) (atStep u v 2) m n 1 1

variable {r s t a b m n u v : ℝ}

theorem cross_left (h : r≤1) (m n : ℝ) : crossAt m n r=m := by
  unfold crossAt
  rw [max_eq_left ((min_le_right ..).trans (by linarith : r-1≤0))]
  simp [blend]

theorem cross_right (h : 2≤r) (m n : ℝ) : crossAt m n r=n := by
  unfold crossAt
  rw [min_eq_left (by linarith : 1≤r-1),max_eq_right zero_le_one]
  simp [blend]

theorem cross_mid (h : 0≤r) (k : r≤3) (m n : ℝ) :
    crossAt m n (1+r/3)=atStep m n r := by
  unfold crossAt
  rw [show 1+r/3-1=r/3 by ring,min_eq_right (by linarith),max_eq_right (by linarith)];rfl

theorem cross_span (m n t : ℝ) : span m n (crossAt m n t) :=
  between (le_max_left ..) (max_le zero_le_one (min_le_left ..)) _ _

theorem trench_left (h : r≤1) : trench r= -r := ite_eq_left h
theorem trench_right (h : 2≤r) : trench r=r-3 := by
  simp [trench,h,show ¬r≤1 by linarith]

theorem trench_mid (h : 0≤r) (k : r≤3) :
    trench (1+r/3)=blend (peak r) (-1) (-2) := by
  unfold trench
  split
  · rw [show r=0 by linarith];norm_num [blend,peak]
  split
  · rw [show r=3 by linarith];norm_num [blend,peak]
  rw [show 3*(1+r/3-1)=r by ring];unfold blend;ring

theorem corridor_Z {P : Rule}
    (g : ∀ t, 0≤t → t≤3 → P (atStep u v t) (crossAt m n t) (trench t) 1) :
    Wires .Z P (middle u v m n) (upper u v m n) := by
  have mid (r : ℝ) (h : 0≤r) (k : r≤3) :
      P (atStep (atStep u v 1) (atStep u v 2) r) (atStep m n r)
        (blend (peak r) (-1) (-2)) 1 := by
    rw [mid_step,←cross_mid h k,←trench_mid h k]
    exact g _ (by linarith) (by linarith)
  refine .join (.join (.Z ?_) (.Z ?_)) (.join (.join (.Z ?_) (.Z ?_)) (.Z ?_))
  · intro r l k
    simpa [entry0,cross_left k,trench_left k,show blend r 0 (-1)= -r by simp [blend]]
      using g r l (by linarith)
  · intro r l k
    have e : 2≤3-r := by linarith
    simpa [entry2,cross_right e,trench_right e,show 3-r-3= -r by ring,
      show blend r 0 (-1)= -r by simp [blend]] using g (3-r) (by linarith) (by linarith)
  · intro r l k
    simpa [entry0,peak_left l k] using mid r l (by linarith)
  · intro r l k
    simpa [entry1,peak_mid l k,show blend 1 (-1) (-2)= -2 by norm_num [blend]]
      using mid (1+r) (by linarith) (by linarith)
  · intro r l k
    simpa [entry2,peak_right l k] using mid (3-r) (by linarith) (by linarith)

theorem corridor_Y {P : Rule}
    (g : ∀ t, 0≤t → t≤3 → P (atStep u v t) 1 (crossAt m n t) (atStep a b t)) :
    Wires .Y P (upper u v m n) (arc (u,a,1) (v,b,1)) := by
  have mid (r : ℝ) (h : 0≤r) (k : r≤3) :
      P (atStep (atStep u v 1) (atStep u v 2) r) 1 (atStep m n r)
        (atStep (atStep a b 1) (atStep a b 2) r) := by
    rw [mid_step,mid_step,←cross_mid h k]
    exact g _ (by linarith) (by linarith)
  rw [thirds2,slope3,union_right_comm,thirds2 (atStep u v 1)]
  refine .join (.join (.Y ?_) (.Y ?_)) (.join (.join (.Y ?_) (.Y ?_)) (.Y ?_))
  · intro r l k
    simpa [entry0,cross_left k] using g r l (by linarith)
  · intro r l k
    simpa [entry2,cross_right (by linarith : 2≤3-r)] using g (3-r) (by linarith) (by linarith)
  · intro r l k
    simpa [entry0] using mid r l (by linarith)
  · intro r l k
    simpa [entry1] using mid (1+r) (by linarith) (by linarith)
  · intro r l k
    simpa [entry2] using mid (3-r) (by linarith) (by linarith)

end
end HardPetal.Board
