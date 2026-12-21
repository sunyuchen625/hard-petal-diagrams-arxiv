import CapDye

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {f g : Paint} {w : Word}

theorem arms_color (l : i<2*n+1) (f g : Paint) :
    Wires .Y (Tint n f g) (spoke n (slope n) f i) (spoke n (slope n) g i) := by
  apply Wires.join
  · apply Wires.Y
    intro r a b
    refine ⟨i,l,r,0,⟨a,b,le_rfl,zero_le_one,.inl rfl⟩,?_,?_,?_⟩
    · simp [ray,tip,Fan.outerX,Fan.outerZ,fan,blend];ring
    all_goals simp [color,blend]
  apply Wires.Y
  intro r a b
  refine ⟨i,l,r,1,⟨a,b,zero_le_one,le_rfl,.inr (.inr rfl)⟩,?_,?_,?_⟩
  · simp [ray,tip,Fan.outerX,Fan.outerZ,fan,blend];ring
  all_goals simp [color,blend]

theorem beam_color (l : i<2*n+1) (f g : Paint) :
    Wires .Y (Tint n f g) (beam n (slope n) f i) (beam n (slope n) g i) := by
  apply Wires.Y
  intro t a b
  refine ⟨i,l,1,t,⟨zero_le_one,le_rfl,a,b,.inr (.inl rfl)⟩,?_,?_,?_⟩
  · simp [ray,tip,Fan.outerX,Fan.outerZ,fan]
  all_goals simp [color,blend]

theorem repaint (h : 1≤n) (s : Sorted n g.h f.h) :
    Iso (sketch n (slope n) f) (sketch n (slope n) g) := by
  exact Wires.iso (d:=.Y) ((Wires.finite (finite_Iio _) fun _ a => arms_color a f g).join
    (Wires.finite (finite_Iio _) fun _ a => beam_color a f g)) (tint_safe h s)

theorem normalize (h : 1≤n) {d : Labels} (p : Pencil n d) (m : Frame)
    (s : Sorted n y f.h) :
    Iso (m.apply '' sketch n d f) (display n y) := by
  rw [←canonical]
  exact (m.iso (sketch_poly ..)).symm.trans
    ((rotate p (pencil n) h f).trans (repaint (g:=plain y) h s))

end
end HardPetal.Petal.Fill
