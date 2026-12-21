import OutsideRegions

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

variable {E : Set Plane} {H I : Plane} {c : Plane → ℝ}

theorem move_x (F O : Plane) (t : ℝ) : x F (O+t • F)=x F O := by
  simp [x,det]
  ring

theorem move_y (F O : Plane) (t : ℝ) : y F (O+t • F)=y F O+t*y F F := by
  simp [y]
  ring

theorem outgoing (h : x F P=x F O) :
    edge F O H P=(1-bar F O H)*(if y F P < y F O then 1 else 0) := by
  simp [edge,bar,h,up,level,blend]

theorem incoming (h : x F P=x F O) :
    edge F I O P=(bar F O I-1)*(if y F P < y F O then 1 else 0) := by
  by_cases g : x F O=x F I
  · simp [edge,bar,h,g]
  simp [edge,bar,h,up,level,div_self (sub_ne_zero.mpr g),blend]

theorem nearby (p : Counts F H I E c) (a : O∉E) :
    ∀ᶠ t : ℝ in 𝓝 0, c (O+t • F)=c O ∧ c (O+(-t) • F)=c O := by
  have w : ∀ᶠ t : ℝ in 𝓝 0, c (O+t • F)=c O := by
    have d : Tendsto (fun t : ℝ => O+t • F) (𝓝 0) (𝓝 O) := by
      simpa [ContinuousAt] using (show Continuous (fun t : ℝ => O+t • F) by fun_prop).continuousAt (x:=0)
    filter_upwards [d.eventually (p.1 O a)] with t e
    simp [jump,bar,move_x] at e
    exact sub_eq_zero.mp e
  exact w.and ((show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
    simpa [ContinuousAt] using (continuous_neg (G:=ℝ)).continuousAt (x:=0)).eventually w)

theorem sides (f : F≠0) (t0 : 0<t) (p : Counts F H I E c)
    (m : c (O+t • F) = c (O+(-t) • F))
    (h : exterior (loop O H I E) (O+t • F))
    (e : exterior (loop O H I E) (O+(-t) • F)) : bar F O H=bar F O I := by
  have u := around p f h
  have v := around p f e
  have g := mul_pos t0 (positive f)
  rw [outgoing (move_x ..),incoming (move_x ..),move_y,ite_eq_right (by linarith)] at u
  rw [outgoing (move_x ..),incoming (move_x ..),move_y,ite_eq_left (by linarith)] at v
  linarith

theorem side_det (a : det (H-O) F ≠ 0) (b : det (I-O) F ≠ 0)
    (e : bar F O H=bar F O I) : 0<det (H-O) F * det (I-O) F := by
  have u : det (H-O) F=x F O-x F H := by simp [x,det];ring
  have v : det (I-O) F=x F O-x F I := by simp [x,det];ring
  rw [u] at a
  rw [v] at b
  rw [u,v]
  unfold bar at e
  by_cases j : x F O≤x F H
  · have k : x F O≤x F I := by grind
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (sub_nonpos.mpr j) a)
      (lt_of_le_of_ne (sub_nonpos.mpr k) b)
  have k : x F I<x F O := by grind
  exact mul_pos (sub_pos.mpr (not_le.mp j)) (sub_pos.mpr k)

end
end HardPetal.Petal.Fill.Outside
