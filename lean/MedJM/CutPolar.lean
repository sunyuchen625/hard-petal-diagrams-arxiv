import RoofLoop
import RoofMany

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

/-- Coordinates in the oriented projection plane, relative to the
multiple crossing. Only the parameter t across a sector is normalized. -/
def polar (n : ℕ) (d : Labels) (i : ℕ) (r t : ℝ) : Petal.Plane :=
  let a := (fan n).a i
  let b := (fan n).b i
  (r*blend t ((a-n)*d i) ((b-n)*d (i+1)),r*(blend t a b-n))

def Tip (t : ℝ) : Prop := t=0 ∨ t=1

theorem Tip.unit (h : Tip t) : t∈Icc (0:ℝ) 1 := by rcases h with rfl|rfl <;> simp

theorem canonical_polar (n i : ℕ) (r t : ℝ) :
    polar n (slope n) i r t = ray n i r t := rfl

theorem scale (r t δ : ℝ) :
    polar n d i (r/δ) t = ((polar n d i r t).1/δ,(polar n d i r t).2/δ) := by
  simp only [polar, Prod.mk.injEq]
  constructor <;> ring

theorem on_arm (h : 1≤n) (l : i<2*n+1) (p : Pencil n d) (a : Tip t) (r : ℝ) :
    relation n d (slope n) (n+(polar n d i r t).2)
      (polar n d i r t).1 (ray n i r t).1 := by
  rw [←canonical_polar]
  rcases a with rfl|rfl
  · simpa [polar,blend,mul_assoc] using
      on_line p (pencil n) h l.le (n+r*((fan n).a i-n))
  simpa [polar,blend,mul_assoc] using
      on_line p (pencil n) h l (n+r*((fan n).b i-n))

theorem on_rim (h : 1≤n) (l : i<2*n+1) (p : Pencil n d) (a : t∈Icc (0:ℝ) 1) :
    relation n d (slope n) (n+(polar n d i 1 t).2)
      (polar n d i 1 t).1 (ray n i 1 t).1 := by
  by_cases b : Tip t
  · exact on_arm h l p b 1
  rw [←canonical_polar]
  rcases (show i≤2*n by omega).eq_or_lt with rfl|m
  · right
    have u : t∈Ioo (0:ℝ) 1 :=
      ⟨a.1.lt_of_ne fun k => b (.inl k.symm),a.2.lt_of_ne fun k => b (.inr k)⟩
    refine ⟨t,u,?_⟩
    simp only [polar,(axis_top n).1,(axis_top n).2,p.seam,(pencil n).seam,crest,blend]
    constructor
    · ring
    constructor <;> ring
  have c : (fan n).b i=(fan n).a i := by simp [fan,leftX,rightX,m.ne]
  refine .inl ⟨i,m,t,a,?_⟩
  simp only [polar,c,betweenSlopes,blend]
  constructor <;> ring


end
end HardPetal.Petal.Fill.Cut
