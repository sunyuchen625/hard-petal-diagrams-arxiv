import OutsideJump

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

variable {H I : Plane}

def fence (F P H : Plane) := bar F P H*(if y F P<0 then (1:ℝ) else 0)

def size (F P : Plane) := |x F P| + |y F P|

theorem outside (a : size F H ≤ r) (b : size F I ≤ r)
    (g : r < |x F P| ∨ r < |y F P|) :
    edge F H I P=fence F P H-fence F P I := by
  unfold size at a b
  have ah := abs_le.mp (show |x F H| ≤ r by linarith [abs_nonneg (y F H)])
  have bh := abs_le.mp (show |x F I| ≤ r by linarith [abs_nonneg (y F I)])
  have u := abs_le.mp (show |y F H| ≤ r by linarith [abs_nonneg (x F H)])
  have v := abs_le.mp (show |y F I| ≤ r by linarith [abs_nonneg (x F I)])
  by_cases e : bar F P H=bar F P I
  · simp [edge,fence,e]
  have s : span (x F H) (x F I) (x F P) := by unfold span;unfold bar at e;grind
  have d : x F I≠x F H := fun k => e (by simp [bar,k])
  have l : |x F P| ≤ r := abs_le.mpr (by unfold span at s;grind)
  have w := g.resolve_left l.not_gt
  obtain ⟨t,c,k,_,h⟩ := fit_mix s d
  have z : 0≤1-t := by linarith
  have p : -r≤level F P H I ∧ level F P H I≤r := by
    rw [h]
    unfold blend
    constructor
    · linarith [mul_le_mul_of_nonneg_left u.1 z,mul_le_mul_of_nonneg_left v.1 c]
    linarith [mul_le_mul_of_nonneg_left u.2 z,mul_le_mul_of_nonneg_left v.2 c]
  have u : y F P<level F P H I ↔ y F P<0 := by
    rcases lt_abs.mp w with w|w <;> constructor <;> intro i <;> linarith [abs_nonneg (x F P)]
  simp only [edge,up,u,sub_mul,fence]

def Counts (F H I : Plane) (E : Set Plane) (c : Plane → ℝ) :=
  (∀ P∉E, ∀ᶠ Q in 𝓝 P, c Q-c P=jump F P Q H-jump F P Q I) ∧
  ∃ r : ℝ, ∀ P, r<‖P‖ → c P=fence F P H-fence F P I

theorem initial (f : F≠0) (H I : Plane) :
    Counts F H I (segment ℝ H I) (edge F H I) := by
  obtain ⟨M,k⟩ := far (r:=max (size F H) (size F I)) f
  exact ⟨fun _ p => variation f p,M,fun _ p => outside (le_max_left ..) (le_max_right ..) (k _ p)⟩

end
end HardPetal.Petal.Fill.Outside
