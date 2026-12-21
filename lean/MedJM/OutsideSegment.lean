import OutsideFrame

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

variable {H I : Plane}

def bar (F P H : Plane) : ℝ := if x F P≤x F H then 1 else 0

def level (F P H I : Plane) : ℝ :=
  blend ((x F P-x F H)/(x F I-x F H)) (y F H) (y F I)

def up (F P H I : Plane) : ℝ := if y F P < level F P H I then 1 else 0

/-- Directed ray crossing, with a single convention at vertices. -/
def edge (F H I P : Plane) := (bar F P H-bar F P I)*up F P H I

def jump (F P Q H : Plane) := (bar F Q H-bar F P H)*(if y F P < y F H then (1:ℝ) else 0)

def span (a b t : ℝ) := a≤t ∧ t≤b ∨ b≤t ∧ t≤a

theorem find_mix (v : span a b t) :
    ∃ w : ℝ, 0≤w ∧ w≤1 ∧ blend w a b=t := by
  by_cases h : b=a
  · exact ⟨0,by norm_num,by norm_num,by unfold blend;rcases v with p|p <;> linarith⟩
  have k := sub_ne_zero.mpr h
  refine ⟨(t-a)/(b-a),?_,?_,by unfold blend;field_simp;ring⟩
  · rcases v with p|p
    · exact div_nonneg (by linarith) (by linarith)
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  rcases v with p|p
  · have z : 0<b-a := by rcases lt_or_gt_of_ne h with h|h <;> linarith
    exact (div_le_one z).mpr (by linarith)
  have z : b-a<0 := by rcases lt_or_gt_of_ne h with h|h <;> linarith
  exact (div_le_one_of_neg z).mpr (by linarith)

theorem fit_mix (v : span (x F H) (x F I) (x F P)) (d : x F I≠x F H) :
    ∃ w : ℝ, 0≤w ∧ w≤1 ∧ blend w (x F H) (x F I)=x F P ∧
      level F P H I=blend w (y F H) (y F I) := by
  obtain ⟨w,a,b,g⟩ := find_mix v
  refine ⟨w,a,b,g,?_⟩
  have eq : (x F P-x F H)/(x F I-x F H)=w := by
    rw [div_eq_iff (sub_ne_zero.mpr d),←g]
    unfold blend
    ring
  rw [level,eq]

theorem misses (f : F≠0) (a : P∉segment ℝ H I)
    (v : span (x F H) (x F I) (x F P)) (d : x F I≠x F H) :
    y F P ≠ level F P H I := by
  obtain ⟨w,b,c,h,l⟩ := fit_mix v d
  intro j
  apply a
  rw [segment_eq_image]
  exact ⟨w,⟨b,c⟩,separate f ((xmix ..).trans h) ((ymix ..).trans (j.trans l).symm)⟩

theorem side (f : F≠0) (a : P∉segment ℝ H I)
    (h : x F P=x F H) (d : x F I=x F H) :
    (y F P < y F H) ↔ (y F P < y F I) := by
  have e : ¬span (y F H) (y F I) (y F P) := by
    intro v
    obtain ⟨w,b,c,k⟩ := find_mix v
    apply a
    rw [segment_eq_image]
    refine ⟨w,⟨b,c⟩,separate f ?_ ((ymix ..).trans k)⟩
    rw [xmix,h,d]
    unfold blend
    ring
  constructor <;> intro l <;> by_contra! k <;> exact e (by unfold span;grind)

end
end HardPetal.Petal.Fill.Outside
