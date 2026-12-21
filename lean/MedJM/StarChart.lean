import StarShear

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

def shift (x z : ℝ) : Frame := ⟨x,z,1,zero_lt_one⟩

namespace Axes
variable (m : Axes) (n : ℕ) (O : Petal.Plane)

/-- Translate the crossing to the origin, use three shears, then put
the center at the origin of the local grid coordinates. -/
def chart :=
  (shift n 0).apply ∘ sz (-1/m.b) ∘ sx m.b ∘ sz ((m.a-1)/m.b) ∘
    (shift (-O.2) (-O.1)).apply

theorem line : Uniform (m.chart n O) :=
  ((show Uniform _ from (shift (-O.2) (-O.1)).segment).comp (sz_line _)).comp
    ((sx_line _).comp ((sz_line _).comp (shift n 0).segment))

theorem apply (A : V) :
    m.chart n O A=((n:ℝ)+(m.act (view A-O)).2,A.2.1,(m.act (view A-O)).1) := by
  have a := m.nz
  simp [chart,shift,sx,sz,Frame.apply,act,view]
  constructor <;> field_simp <;> ring

theorem effect (A : V) : proj n (m.chart n O A) = m.act (view A-O) := by
  simp [apply,proj]

theorem in_plane (h : view (m.chart n O A) = view (m.chart n O B)) : view A=view B := by
  have e := view_proj n h
  rw [effect,effect] at e
  exact sub_left_inj.mp (m.injective e)

theorem iso (p : Poly U) : Iso U (m.chart n O '' U) := by
  let f := shift (-O.2) (-O.1)
  have k := f.poly p
  have a := (sz_line ((m.a-1)/m.b)).poly k
  have b := (sx_line m.b).poly a
  have c := (sz_line (-1/m.b)).poly b
  simp only [chart,image_comp]
  exact (f.iso p).trans ((sz_iso _ k).trans ((sx_iso _ a).trans
    ((sz_iso _ b).trans ((shift n 0).iso c))))

end Axes


end
end HardPetal.Petal.Fill.Star
