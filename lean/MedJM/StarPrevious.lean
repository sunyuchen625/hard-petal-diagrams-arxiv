import StarReading

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

/-- Parallel vectors pointing in opposite directions. -/
theorem opposite (a : det P Q=0) (b : P.2*Q.2<0) :
    ∃ c : ℝ, 0<c ∧ P=(-c) • Q := by
  have f : Q.2≠0 := right_ne_zero_of_mul b.ne
  refine ⟨-(P.2/Q.2),?_,?_⟩
  · apply neg_pos.mpr
    rcases mul_neg_iff.mp b with k|k
    · exact div_neg_of_pos_of_neg k.1 k.2
    exact div_neg_of_neg_of_pos k.1 k.2
  rw [neg_neg]
  refine Prod.ext ?_ (div_mul_cancel₀ P.2 f).symm
  change P.1=P.2/Q.2*Q.1
  rw [div_mul_eq_mul_div,eq_div_iff f,mul_comm P.2]
  exact sub_eq_zero.mp a

variable (p : Picture n K)

theorem rays : Increasing n p.depart := by
  have v (i : ℕ) (a : i<2*n+1) : (signed p.depart i).2<0 := by
    rw [signed,p.depart_eq,Prod.smul_snd,smul_eq_mul]
    convert mul_neg_of_pos_of_neg p.frame.pos (left_sign a) using 1
    ring
  have j (i : ℕ) : (signed p.depart i).1=(signed p.depart i).2*p.d i := by
    simp [signed,p.depart_eq,mul_assoc]
  intro i k a b
  rw [det,j i,j k]
  convert mul_pos (mul_pos_of_neg_of_neg (v i (a.trans b)) (v k b))
    (sub_pos.mpr (p.pencil.down _ _ a (by omega))) using 1
  ring

theorem seen (h : 1≤n) : Neighbors n p.depart p.arrive :=
  ordered h (rays p) fun _ a => opposite (p.straight h a).1 (p.straight h a).2


def endA (i : ℕ) := p.frame.apply (L n p.d p.paint i)
def endB (i : ℕ) := p.frame.apply (R n p.d p.paint i)

theorem strokes_chart :
    strokes n p.center p.paint.h (endA p) (endB p) =
      p.frame.apply '' spokeSet n p.d p.paint := by
  simp only [strokes,over,Picture.center,spokeSet,spoke,image_iUnion,image_union,
    Frame.segment,endA,endB]
  simp only [Frame.apply,apex,mul_zero,add_zero]

def input (h : 1≤n) (s : Row (2*n+1) p.paint.h) : Raw n K where
  count := h
  center := p.center
  height := p.paint.h
  distinct := s
  left := endA p
  right := endB p
  local_order := seen p h
  outer := p.chain
  simple i l := of_cap (p.fills i l)
  apart i u j v k := (p.apart i u j v k).mono
    (image_mono (p.fills _ u).chain) (image_mono (p.fills _ v).chain)
  touch i l := by
    rw [strokes_chart]
    exact fun x t => p.touch i l x ((p.fills _ l).chain t)
  trace := by rw [strokes_chart];exact p.trace

theorem same_reading (h : 1≤n) (s : Row (2*n+1) p.paint.h) :
    (input p h s).word=p.read := rfl


end
end HardPetal.Petal.Fill.Star
