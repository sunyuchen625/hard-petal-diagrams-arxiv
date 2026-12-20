import SphereGlue

/-! Coning an arbitrary PL map of a square boundary. In contrast to
Alexander coning the boundary value need not be the identity. -/
namespace HardPetal.Fill
open AmbientTriangle AmbientTriangle.Disk
noncomputable section

def rad (p : Point) := max |p.1| |p.2|
def edge (p : Point) := box 1 p ∧ rim 1 p

theorem le_iff (p : Point) (r : ℝ) : rad p ≤ r ↔ box r p := max_le_iff

theorem radial (p : Point) : box (rad p) p ∧ rim (rad p) p :=
  ⟨(le_iff _ _).mp le_rfl,by
    rcases le_total |p.1| |p.2| with h|h
    · exact .inr (max_eq_right h).symm
    · exact .inl (max_eq_left h).symm⟩

theorem nonneg (p : Point) : 0 ≤ rad p := (abs_nonneg _).trans (le_max_left _ _)

theorem unit (p : Point) : rad p = 1 ↔ edge p := by
  constructor
  · intro h
    have v := radial p
    rw [h] at v
    exact v
  · rintro ⟨hb,h|h⟩
    · exact le_antisymm ((le_iff _ _).mpr hb) (h ▸ (le_max_left |p.1| |p.2|))
    · exact le_antisymm ((le_iff _ _).mpr hb) (h ▸ (le_max_right |p.1| |p.2|))

theorem scaled {r : ℝ} (h : 0<r) {p : Point} (m : edge p) :
    rad (stretch r p) = r := by
  unfold rad stretch
  simp only [abs_mul,abs_of_pos h]
  rcases m with ⟨b,a|a⟩
  · rw [a,mul_one,max_eq_left (mul_le_of_le_one_right h.le b.2)]
  · rw [a,mul_one,max_eq_right (mul_le_of_le_one_right h.le b.1)]

theorem direction {p : Point} (h : 0 < rad p) : edge (unscale (rad p) p) :=
  ⟨unscale_box h (radial p).1,unscale_rim h (radial p).2⟩

def fill (f : Point → Point) (p : Point) := cone f (rad p) p

theorem at_edge (f : Point → Point) {p : Point} (h : edge p) : fill f p = f p := by
  rw [fill,(unit _).mpr h,cone,ite_eq_left ⟨zero_lt_one,h.1⟩]
  simp [stretch,unscale]

theorem formula (f : Point → Point) {p : Point} (h : 0<rad p) :
    fill f p = stretch (rad p) (f (unscale (rad p) p)) := by
  rw [fill,cone,ite_eq_left ⟨h,(radial p).1⟩]

variable {f g : Point → Point}

theorem preserves (a : ∀ p, edge p → edge (f p)) (p : Point) :
    rad (fill f p)=rad p := by
  rcases (nonneg p).eq_or_lt with h|h
  · rw [fill,← h,vanishes,h]
  · rw [formula f h,scaled h (a _ (direction h))]

theorem inverse (a : ∀ p, edge p → edge (f p)) (b : ∀ p, edge p → g (f p)=p) (p : Point) :
    fill g (fill f p) = p := by
  change cone g (rad (fill f p)) (fill f p)=p
  rw [preserves a]
  rcases (nonneg p).eq_or_lt with h|h
  · rw [fill,← h,vanishes,vanishes]
  rw [cone,ite_eq_left ⟨h,by exact (le_iff _ _).mp (preserves a p).le⟩,
    formula f h,(rescale h _).2,b _ (direction h),(rescale h _).1]

end
end HardPetal.Fill
