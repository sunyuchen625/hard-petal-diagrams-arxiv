import CutRadial

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

/-- At each visit there is an outgoing ray and at the next visit an
incoming ray. Their available lengths and height slopes are independent. -/
structure Germs (n : ℕ) where
  d : Labels
  pencil : Pencil n d
  h : Labels
  row : Row (2*n+1) h
  reach : ℕ → ℝ → ℝ
  pos : ∀ i<2*n+1, ∀ t, Tip t → 0<reach i t
  rise : ℕ → ℝ → ℝ

namespace Germs
variable (g : Germs n)
def point (i : ℕ) (t r : ℝ) : V :=
  let b := polar n g.d i r t
  (n+b.2,blend t (g.h i) (g.h (i+1)) + r*g.rise i t,b.1)

def out (i : ℕ) (t : ℝ) := g.point i t (g.reach i t)
def arm (i : ℕ) (t a b : ℝ) := arc (g.point i t a) (g.point i t b)
def endArms (i : ℕ) (t : ℝ) := g.arm i t 0 (g.reach i t)
def allArms := ⋃ i∈slots (2*n+1), g.endArms i 0 ∪ g.endArms i 1
def short (δ : ℝ) := ⋃ i∈slots (2*n+1), g.arm i 0 0 δ ∪ g.arm i 1 0 δ
def bridge (i : ℕ) (δ : ℝ) := arc (g.point i 0 δ) (g.point i 1 δ)

theorem point_zero (i : ℕ) :
    g.point i 0 0=apex n (g.h i) ∧ g.point i 1 0=apex n (g.h (i+1)) := by
  simp [point,polar,apex,blend]

@[simp] theorem projection (i : ℕ) (t r : ℝ) :
    proj n (g.point i t r)=polar n g.d i r t := by simp [point,proj]

theorem arm_mem {a b : ℝ} (l : a<b) :
    A∈g.arm i t a b ↔ ∃ r∈Icc a b, A=g.point i t r := by
  have f (s : ℝ) :
      (blend s (g.point i t a).1 (g.point i t b).1,
       blend s (g.point i t a).2.1 (g.point i t b).2.1,
       blend s (g.point i t a).2.2 (g.point i t b).2.2) = g.point i t (blend s a b) := by
    simp only [point,polar,blend,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  constructor
  · intro e
    obtain ⟨s,p,q,rfl⟩ := interp.mp e
    exact ⟨_,⟨lo l.le p,hi l.le q⟩,f s⟩
  rintro ⟨r,⟨p,q⟩,rfl⟩
  have z : 0<b-a := sub_pos.mpr l
  apply interp.mpr
  refine ⟨(r-a)/(b-a),div_nonneg (sub_nonneg.mpr p) z.le,
    (div_le_one z).mpr (by linarith),?_⟩
  have k : blend ((r-a)/(b-a)) a b=r := by unfold blend;field_simp;ring
  exact (f _).trans (by rw [k])

theorem bridge_view (w : A∈g.bridge i δ) :
    ∃ t∈Icc (0:ℝ) 1, proj n A=polar n g.d i δ t ∧
      A.2.1=blend t (g.point i 0 δ).2.1 (g.point i 1 δ).2.1 := by
  obtain ⟨t,a,b,rfl⟩ := interp.mp w
  refine ⟨t,⟨a,b⟩,Prod.ext ?_ ?_,rfl⟩ <;> simp [proj,polar,blend] <;> ring
end Germs


end
end HardPetal.Petal.Fill.Cut
