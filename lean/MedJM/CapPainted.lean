import CapRepaint

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

/-- Polygonal petal data in a fixed oriented chart. The spoke
lengths amount to the choice of a sufficiently small cut along each
ray. The outer boundary of a cap may have arbitrarily many edges.
The only order constraint on heights occurs at the central crossing. -/
structure Picture (n : ℕ) (K : Set V) where
  frame : Frame
  d : Labels
  pencil : Pencil n d
  paint : Paint
  chain : ℕ → Set V
  disk : ℕ → Set V
  fills : ∀ i<2*n+1, Cap (frame.apply (L n d paint i)) (frame.apply (R n d paint i))
    (chain i) (disk i)
  apart : ∀ i<2*n+1, ∀ j<2*n+1, i≠j → Disjoint (view '' disk i) (view '' disk j)
  touch : ∀ i<2*n+1, Seam (disk i) (frame.apply '' spokeSet n d paint)
    {frame.apply (L n d paint i),frame.apply (R n d paint i)}
  trace : K=frame.apply '' spokeSet n d paint ∪ ⋃ i∈slots (2*n+1), chain i

/-- Readings by comparison with a specified row of labels. -/
structure Drawing (n : ℕ) (y : Labels) (K : Set V) extends Picture n K where
  order : Sorted n y paint.h

variable {K : Set V}

theorem Drawing.poly (a : Drawing n y K) : Poly K := by
  rw [a.trace]
  exact (a.frame.poly (spoke_poly ..)).join (.finite (finite_Iio _) fun _ g => (a.fills _ g).poly)

theorem Drawing.trim (a : Drawing n y K) :
    Iso K (a.frame.apply '' sketch n a.d a.paint) := by
  have h := family (finite_Iio (2*n+1)) a.fills
    (fun i g j t k => disjoint_left.mpr fun {x} r s =>
      disjoint_left.mp (a.apart i g j t k) (mem_image_of_mem _ r) (mem_image_of_mem _ s))
    (a.frame.poly (spoke_poly ..)) (fun i g x v w => (a.touch i g x w x v rfl).2)
  rw [←a.trace] at h
  simpa only [sketch,image_union,image_iUnion,beam,Frame.segment] using h

theorem Drawing.iso (a : Drawing n y K) (h : 1≤n) : Iso K (display n y) :=
  a.trim.trans (normalize h a.pencil a.frame a.order)

end
end HardPetal.Petal.Fill
