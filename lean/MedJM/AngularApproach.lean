import AngularRay

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

theorem small (x : Plane) : ∃ r : ℝ, 0<r ∧ ‖r • x‖<1/4 := by
  have t := norm_nonneg x
  have b : 0<1+‖x‖ := by linarith
  have e : 0<(1:ℝ)/4/(1+‖x‖) := by positivity
  refine ⟨_,e,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos e,div_mul_eq_mul_div,div_lt_iff₀ b]
  linarith

theorem ray_point (n b i : ℕ) : ∃ p∈band n b, proj n p∈beam n i := by
  obtain ⟨r,d,e⟩ := small (dir n i)
  exact ⟨_,band_sample n b e,by rw [at_point];exact ⟨r,d,rfl⟩⟩

theorem gap_point (h : 1≤n) (l : i<L n) (b : ℕ) :
    ∃ p∈band n b, proj n p∈gap n i := by
  obtain ⟨r,d,e⟩ := small (dir n i+dir n (next n i))
  refine ⟨_,band_sample n b e,?_⟩
  rw [at_point,smul_add]
  exact ⟨(coordinates ..).1.symm ▸ mul_pos d (direct h l),
    (coordinates ..).2.symm ▸ mul_pos d (direct h l)⟩

theorem into (a : x∈gap n i) (c : y∈wedge n i) {s t : ℝ} (d : 0<s) (e : 0≤t) :
    s • x+t • y∈gap n i := by
  have r (u : Plane) : det u (s • x+t • y)=s*det u x+t*det u y := by simp [det];ring
  have k (u : Plane) : det (s • x+t • y) u=s*det x u+t*det y u := by simp [det];ring
  constructor
  · rw [r];exact add_pos_of_pos_of_nonneg (mul_pos d a.1) (mul_nonneg e c.1)
  rw [k];exact add_pos_of_pos_of_nonneg (mul_pos d a.2) (mul_nonneg e c.2)

theorem Legal.visible (f : Legal w n) (l : i<L n) (s : p∈band n b) (k : proj n p∈gap n i) :
    p∈Flat.up (curve w) ∩ down (curve w) := by
  rw [overlap n,f.ink];exact clean f.depth l k s.1

theorem Legal.agree (f : Legal w n) (l : i<L n)
    (s : p∈band n b) (k : proj n p∈gap n i)
    (m : q∈band n b) (g : proj n q∈wedge n i)
    {S : Set V} (z : q∈S) (t : Flat.up (curve w) ∩ down (curve w) ⊆ S)
    {C : Atlas (curve w)ᶜ G} (d : Triv C (band n b) u) (e : Triv C S v) :
    u p*(v p)⁻¹=u q*(v q)⁻¹ := by
  have a : segment ℝ p q ⊆ band n b ∩ S := by
    rintro _ ⟨x,y,r,j,c,rfl⟩
    have a := band_convex n b s m r j c
    refine ⟨a,?_⟩
    rcases r.eq_or_lt with rfl|r
    · rw [zero_add] at c;simpa [c] using z
    exact t (f.visible l a (by rw [at_band _ _ _ c];exact into k g r j))
  exact (Triv.compare (d.mono (a.trans inter_subset_left)) (e.mono (a.trans inter_subset_right))
    (a.trans (inter_subset_left.trans (f.free b)))).equal
      (convex_segment ..).isPreconnected (left_mem_segment ..) (right_mem_segment ..)

end
end HardPetal.Angular
