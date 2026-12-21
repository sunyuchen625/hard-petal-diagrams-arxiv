import ZoneExterior

namespace HardPetal.Zone
open AmbientTriangle Set Filter Topology Petal Flat
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

def ink (n : ℕ) := ⋃ i∈Iio (2*n+1), outline n i
def petals (n : ℕ) := ⋃ i∈Iio (2*n+1), sector n i
def outside (n : ℕ) := (petals n)ᶜ
theorem trace_set (n : ℕ) (y : Board.Labels) :
    proj n '' display n y=ink n := by
  simp only [display,image_iUnion,Petal.image,Board.slots,ink]

theorem petals_iff : x∈petals n ↔ ∃ i<2*n+1, x∈sector n i := by simp [petals]
theorem drawn : x∈ink n ↔ ∃ i<2*n+1, x∈outline n i := by simp [ink]

theorem whole (n i : ℕ) : IsCompact (sector n i) := by
  have u : sector n i = (fun a : ℝ × ℝ => ray n i a.1 a.2) ''
      (Icc 0 1 ×ˢ Icc 0 1) := by
    ext p
    constructor
    · rintro ⟨r,a,t,b,rfl⟩;exact ⟨(r,t),⟨a,b⟩,rfl⟩
    rintro ⟨⟨r,t⟩,⟨a,b⟩,rfl⟩
    exact ⟨r,a,t,b,rfl⟩
  rw [u]
  apply (isCompact_Icc.prod isCompact_Icc).image
  unfold ray tip Fan.outerX Fan.outerZ Vertical.blend
  fun_prop

theorem shrunk {r t : ℝ} (a : ℝ) : a • ray n i r t=ray n i (a*r) t := by
  ext <;> simp [ray,mul_assoc]

theorem compact (n : ℕ) : IsCompact (petals n) :=
  (finite_Iio _).isCompact_biUnion (fun _ _ => whole ..)

theorem connected (n : ℕ) : IsConnected (outside n) := by
  apply exterior (compact n) (petals_iff.mpr ⟨0,by omega,central ..⟩)
  intro x a r b
  obtain ⟨i,l,t,⟨k,d⟩,u,s,rfl⟩ := petals_iff.mp a
  rw [shrunk]
  exact petals_iff.mpr ⟨i,l,r*t,⟨mul_nonneg b.1 k,
    (mul_le_of_le_one_left k b.2).trans d⟩,u,s,rfl⟩

theorem blank (h : 1≤n) : x∉ink n ↔ x∈outside n ∨ ∃ i<2*n+1, x∈inner n i := by
  constructor
  · intro g
    by_cases a : x∈petals n
    · obtain ⟨i,k,e⟩ := petals_iff.mp a
      right
      refine ⟨i,k,?_⟩
      by_contra t
      exact g (drawn.mpr ⟨i,k,(border_iff h k).mpr ⟨e,t⟩⟩)
    exact .inl a
  rintro (a|⟨i,g,m⟩) b <;> obtain ⟨j,l,d⟩ := drawn.mp b
  · exact a (petals_iff.mpr ⟨j,l,outer_sub _ _ d⟩)
  obtain rfl := exclusive h g l m (outer_sub _ _ d)
  exact ((border_iff h l).mp d).2 m

def sample (n i : ℕ) := ray n i (1/2) (1/2)
theorem sample_in (h : 1≤n) (g : i<2*n+1) : sample n i∈inner n i :=
  (inner_at h g _ _).mpr (by norm_num)

end
end HardPetal.Zone
