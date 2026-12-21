import StrandSteps
import SpaceMirrorNumber

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Grid Chords Petal Space
variable {b : Bool} {m t : ℕ}

theorem poly_band (D : ℕ) (a b : ℝ) : Poly (band D a b) :=
  Poly.finite (finite_Iio _) (fun _ _ => .line ..)

theorem poly_path (D : ℕ) (r a : ℝ) (w : Schedule) : Poly (Strand.path D r a w) := by
  induction w generalizing a with
  | nil => exact poly_band ..
  | cons h w ih =>
    obtain ⟨z,c⟩ := h
    rw [Strand.path]
    refine .join (.join (poly_band ..) ?_) (ih _)
    exact .join (.join (.join (.line ..) (.line ..)) (.line ..))
      (Poly.finite (finite_Iio _) (fun _ _ => .line ..))

theorem poly_positive (D t : ℕ) : Poly (positive D t) :=
  .join (poly_path ..) (Poly.finite (finite_Iio _) (fun _ _ =>
    .join (.join (.line ..) (.line ..)) (.line ..)))

theorem poly_torus (D t : ℕ) (b : Bool) : Poly (torus D t b) := by
  cases b
  · exact Board.linear_poly (reflects _) (poly_positive ..)
  exact poly_positive ..

/-- A centering translation identifies the reflected drawing with
the mirror in the spherical definition of the knot type. -/
theorem center (D t : ℕ) : Spherical (Space.flip '' positive D t) (torus D t false) := by
  have h : Board.lineMap Space.flip := by
    apply Board.linear;intros;simp [Space.flip,blend];ring
  have a := Board.linear_poly h (poly_positive D t)
  have e := Board.translateX 0 (↑(D-1)) a
  rw [image_image,show (fun x => Board.shift 0 (↑(D-1)) (Space.flip x))=reflection D by
    funext x; simp [Board.shift,Space.flip,reflection];ring] at e
  exact realized (Board.compact_poly a) e

theorem both_signs (h : Presented (torus D t b)) :
    ∃ a : Presented (positive D t), petalNumber (torus D t b) h=petalNumber _ a := by
  cases b
  · have a := h.through (reflected_compact (Board.compact_poly (poly_positive ..)))
      (center D t).symm
    have e := mirror_number a
    have j : Space.flip '' (Space.flip '' positive D t)=positive D t := by
      rw [image_image,show (fun x => Space.flip (Space.flip x))=id from funext invert,image_id]
    obtain ⟨w,g,m,l⟩ := (minimum a.mirror).2
    rw [j] at m
    have k : Presented (positive D t) :=
      ⟨Board.compact_poly (poly_positive ..),w,g.1,m⟩
    exact ⟨k,((invariant_number h a (center D t).symm).trans e.symm).trans
      (l.symm.trans ((minimal_length k g.1 m).mp g))⟩
  exact ⟨h,rfl⟩

variable (l : Shape N D m b)
include l

theorem identifies :
    ∃ a : Presented (positive D (turns D m b)),
      petalNumber _ (presented l.word)=petalNumber _ a := by
  have u := (larger_steps l).2.1
  have w := (presented l.word).through (Board.compact_poly (poly_torus ..)) u
  obtain ⟨a,g⟩ := both_signs w
  exact ⟨a,(invariant_number _ _ u).trans g⟩

end
end HardPetal.Strand
