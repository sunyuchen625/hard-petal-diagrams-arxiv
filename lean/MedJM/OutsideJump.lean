import OutsideSegment

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

variable {H I : Plane}

theorem fixed (d : x F P ≠ x F H) : ∀ᶠ Q in 𝓝 P, bar F Q H=bar F P H := by
  rcases lt_or_gt_of_ne d with l|l
  · filter_upwards [(cx F).continuousAt.eventually (gt_mem_nhds l)] with Q a
    exact (ite_eq_left (show x F Q<x F H from a).le).trans (ite_eq_left l.le).symm
  filter_upwards [(cx F).continuousAt.eventually (lt_mem_nhds l)] with Q a
  exact (ite_eq_right (show x F H<x F Q from a).not_ge).trans (ite_eq_right l.not_ge).symm

theorem cLevel (F H I : Plane) : Continuous (fun P => level F P H I) := by
  unfold level blend x det y
  fun_prop

theorem fixed_up (d : y F P≠level F P H I) :
    ∀ᶠ Q in 𝓝 P, up F Q H I=up F P H I := by
  rcases lt_or_gt_of_ne d with l|l
  · filter_upwards [(isOpen_lt (cy F) (cLevel F H I)).eventually_mem l] with Q g
    change y F Q < level F Q H I at g
    exact (ite_eq_left g).trans (ite_eq_left l).symm
  filter_upwards [(isOpen_lt (cLevel F H I) (cy F)).eventually_mem l] with Q g
  change level F Q H I < y F Q at g
  exact (ite_eq_right g.not_gt).trans (ite_eq_right l.not_gt).symm

theorem endpoint {k : ℝ} (h : x F P=x F H → k=y F H) :
    ∀ᶠ Q in 𝓝 P, jump F P Q H =
      (bar F Q H-bar F P H)*(if y F P<k then (1:ℝ) else 0) := by
  by_cases d : x F P=x F H
  · rw [h d];exact Eventually.of_forall fun _ => rfl
  filter_upwards [fixed d] with Q g
  simp [jump,g]

/-- At any point off a segment both discontinuities are accounted
for by its two endpoints. This includes vertical segments. -/
theorem variation (f : F≠0) (a : P∉segment ℝ H I) :
    ∀ᶠ Q in 𝓝 P, edge F H I Q-edge F H I P=jump F P Q H-jump F P Q I := by
  by_cases d : x F I=x F H
  · have k : ∀ Q, bar F Q I=bar F Q H := fun Q => by simp [bar,d]
    have b : x F P=x F H → (y F P<y F H ↔ y F P<y F I) := fun e => side f a e d
    by_cases l : x F P=x F H
    · exact Eventually.of_forall fun Q => by simp only [edge,k,jump,b l];ring
    filter_upwards [fixed l] with Q g
    simp [edge,jump,k,g]
  by_cases v : span (x F H) (x F I) (x F P)
  · have k : x F P=x F H → level F P H I=y F H := fun e => by simp [level,e,blend]
    have b : x F P=x F I → level F P H I=y F I :=
      fun e => by simp [level,e,div_self (sub_ne_zero.mpr d),blend]
    filter_upwards [fixed_up (misses f a v d),endpoint k,endpoint b] with Q l i j
    rw [edge,edge,l,i,j,up]
    ring
  have h : x F P≠x F H := fun e => v (by unfold span;grind)
  have i : x F P≠x F I := fun e => v (by unfold span;grind)
  have e : bar F P H=bar F P I := by unfold bar span at *;grind
  filter_upwards [fixed h,fixed i] with Q b c
  simp [edge,jump,b,c,e]

end
end HardPetal.Petal.Fill.Outside
