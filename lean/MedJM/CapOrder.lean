import CapFan

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {d e : Labels} {u v x z : ℝ}

def betweenSlopes (d : Labels) (i : ℕ) (r : ℝ) := blend r (d i) (d (i+1))

theorem Pencil.bounds (p : Pencil n d) (a : i<2*n) (b : t∈Icc (0:ℝ) 1) :
    d (i+1)≤betweenSlopes d i t ∧ betweenSlopes d i t≤d i := by
  have c := p.down i (i+1) (by omega) a
  unfold betweenSlopes blend
  constructor <;> linarith [mul_nonneg b.1 (sub_nonneg.mpr c.le),
    mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr c.le)]

theorem Pencil.le (p : Pencil n d) (a : i≤j) (b : j≤2*n) : d j≤d i := by
  rcases a.eq_or_lt with rfl|l
  · exact le_rfl
  exact (p.down _ _ l b).le

theorem Pencil.order (p : Pencil n d) (a : i<2*n) (b : j<2*n)
    (s : t∈Icc (0:ℝ) 1) (w : u∈Icc (0:ℝ) 1) :
    betweenSlopes d j u ≤ betweenSlopes d i t ↔ (i:ℝ)+t≤(j:ℝ)+u := by
  have c := p.down i (i+1) (by omega) a
  have l := p.down j (j+1) (by omega) b
  have k := p.bounds a s
  have h := p.bounds b w
  rcases lt_trichotomy i j with r|rfl|r
  · have m : (i:ℝ)+1≤j := by exact_mod_cast r
    exact iff_of_true (h.2.trans ((p.le r b.le).trans k.1)) (by linarith [s.2,w.1])
  · unfold betweenSlopes blend
    rw [add_le_add_iff_left]
    constructor
    · intro e
      by_contra! g
      linarith [mul_pos (sub_pos.mpr g) (sub_pos.mpr c)]
    intro g
    linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr c.le)]
  have m : (j:ℝ)+1 ≤ i := by exact_mod_cast r
  have q := p.le r a.le
  constructor
  · intro e
    have o : i=j+1 := by
      by_contra g
      linarith [p.down (j+1) i (by omega) a.le]
    have f : t=0 := by
      by_contra g
      unfold betweenSlopes blend at *
      linarith [mul_pos (lt_of_le_of_ne s.1 (Ne.symm g)) (sub_pos.mpr c)]
    have y : u=1 := by
      by_contra g
      unfold betweenSlopes blend at *
      linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne w.2 g)) (sub_pos.mpr l)]
    rw [o,f,y];simp
  intro e
  have o : (i:ℝ)=(j:ℝ)+1 := by linarith [w.2,s.1]
  have f : t=0 := by linarith [w.2,s.1]
  have y : u=1 := by linarith [w.2,s.1]
  rw [f,y,show i=j+1 by exact_mod_cast o]
  simp [betweenSlopes,blend]

end
end HardPetal.Petal.Fill
