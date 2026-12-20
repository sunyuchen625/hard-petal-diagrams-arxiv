import LiftEnvelope

namespace HardPetal.Vertical
noncomputable section
open AmbientTriangle

def window (R t x y : ℝ) := min (2*R*t) (min (3*R-|x|) (3*R-|y|))

theorem windowPL (R : ℝ) : PL (fun u => window R u.1 u.2.1 u.2.2.1) :=
  (PL.time.scale (2*R)).lo (((PL.c (3*R)).sub PL.x.abs).lo ((PL.c (3*R)).sub PL.y.abs))

/-- The two outer ramps have slopes 1/2 and 3/2. Clipping to
these ramps fixes both ends of each vertical line. -/
def floorF (R : ℝ) : Fibre :=
  Fibre.ident.lower ((Fibre.line 1 (by norm_num) (fun t x y => -window R t x y) (windowPL R).neg).upper
    ((Fibre.line (1/2) (by norm_num) (fun _ _ _ => -(5*R/2)) (.c _)).upper
      (Fibre.line (3/2) (by norm_num) (fun _ _ _ => -(5*R/2)) (.c _))))

def ceilF (R : ℝ) : Fibre :=
  Fibre.ident.upper ((Fibre.line 1 (by norm_num) (window R) (windowPL R)).lower
    ((Fibre.line (1/2) (by norm_num) (fun _ _ _ => 5*R/2) (.c _)).lower
      (Fibre.line (3/2) (by norm_num) (fun _ _ _ => 5*R/2) (.c _))))

def compactify (R : ℝ) (g : Fibre) := (floorF R).upper ((ceilF R).lower g)

theorem floor_eq (R t x y z : ℝ) :
    (floorF R).up t x y z =
      min z (max (z-window R t x y) (max (1/2*z-5*R/2) (3/2*z-5*R/2))) := by
  simp only [floorF,Fibre.lower,Fibre.upper,Fibre.ident,Fibre.line,one_mul,sub_eq_add_neg]

theorem ceiling_eq (R t x y z : ℝ) :
    (ceilF R).up t x y z =
      max z (min (z+window R t x y) (min (1/2*z+5*R/2) (3/2*z+5*R/2))) := by
  simp only [ceilF,Fibre.lower,Fibre.upper,Fibre.ident,Fibre.line,one_mul]

theorem compact_eq (R : ℝ) (g : Fibre) (t x y z : ℝ) :
    (compactify R g).up t x y z =
      max ((floorF R).up t x y z) (min ((ceilF R).up t x y z) (g.up t x y z)) := rfl

def exterior (R : ℝ) : Set V := {p | 3*R≤|p.1| ∨ 3*R≤|p.2.1| ∨ 5*R≤|p.2.2|}

theorem fixed (R : ℝ) (g : Fibre) (t x y z : ℝ) (out : t=0 ∨ (x,y,z)∈exterior R) :
    (compactify R g).up t x y z=z := by
  have vanish : window R t x y ≤ 0 ∨ z≤-(5*R) ∨ 5*R≤z := by
    rcases out with rfl|hx|hy|hz
    · left; unfold window; exact min_le_of_left_le (by simp)
    · left; unfold window; exact min_le_of_right_le (min_le_of_left_le (sub_nonpos.mpr hx))
    · left; unfold window; exact min_le_of_right_le (min_le_of_right_le (sub_nonpos.mpr hy))
    · change 5*R≤|z| at hz
      rw [abs_eq_max_neg,le_max_iff] at hz
      right; rcases hz with h|h <;> [exact .inr h; exact .inl (by linarith)]
  rw [compact_eq,floor_eq,ceiling_eq]
  apply le_antisymm
  · refine max_le (min_le_left _ _) (min_le_of_left_le (max_le le_rfl ?_))
    rw [min_le_iff,min_le_iff]
    rcases vanish with h|h|h
    · left; linarith
    · right; right; linarith
    · right; left; linarith
  · apply le_max_of_le_left
    refine le_min le_rfl ?_
    rw [le_max_iff,le_max_iff]
    rcases vanish with h|h|h
    · left; linarith
    · right; left; linarith
    · right; right; linarith

def Bounded (R : ℝ) (p : Mark) := |p.x|≤R ∧ |p.y|≤R ∧ |p.z|≤R ∧ |p.h|≤R

theorem agrees {R : ℝ} {p : Mark} (hp : Bounded R p) {g : Fibre} (e : g.value p=p.h) :
    (compactify R g).value p=p.h := by
  obtain ⟨hx,hy,hz,hh⟩ := hp
  have hw : 2*R≤window R 1 p.x p.y :=
    le_min (by linarith) (le_min (by linarith) (by linarith))
  rw [abs_le] at hz hh
  unfold Fibre.value at e ⊢
  rw [compact_eq,floor_eq,ceiling_eq,e]
  have lo : max (p.z-window R 1 p.x p.y) (max (1/2*p.z-5*R/2) (3/2*p.z-5*R/2)) ≤ p.h :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have hi : p.h ≤ min (p.z+window R 1 p.x p.y) (min (1/2*p.z+5*R/2) (3/2*p.z+5*R/2)) :=
    le_min (by linarith) (le_min (by linarith) (by linarith))
  rw [min_eq_right (le_max_of_le_right hi),max_eq_right (min_le_of_right_le lo)]

end
end HardPetal.Vertical
