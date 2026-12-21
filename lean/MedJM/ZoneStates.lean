import ZoneSheets

namespace HardPetal.Zone
open AmbientTriangle Set Filter Topology Petal Flat
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

variable {C : Atlas Kᶜ G} {a : ℕ → G} {Y : Type}
def fixed (n : ℕ) (a : ℕ → G) (r : Action G Y) := ∃ x, ∀ i<2*n+1, r (a i) x=x

theorem Reading.sections (f : Reading n K C u v a) (h : 1≤n) (k : IsCompact K)
    (b : Simple K n) (e : proj n '' K=ink n) (r : Action G Y) : Has C r ↔ fixed n a r := by
  obtain ⟨w,g⟩ := (connected n).1
  have off : ∃ p∈Flat.up K ∩ down K, u p=v p := by
    refine ⟨point n w 0,?_,?_⟩
    · rw [overlap n,e,at_point];exact (blank h).mpr (.inl g)
    exact mul_inv_eq_one.mp (f.zero _ (by rw [at_point];exact g))
  rw [fixed_iff f.top f.bot (b.thick k) off]
  constructor
  · rintro ⟨x,t⟩
    refine ⟨x,?_⟩
    intro i l
    have z : proj n (point n (sample n i) 0)∈inner n i := by rw [at_point];exact sample_in h l
    rw [←f.one _ l _ z]
    exact t _ (by rw [overlap n,e];exact (blank h).mpr (.inr ⟨i,l,z⟩))
  rintro ⟨x,t⟩
  refine ⟨x,?_⟩
  intro p m
  rw [overlap n,e,blank h] at m
  rcases m with d|⟨i,l,g⟩
  · rw [f.zero _ d,map_one];rfl
  rw [f.one _ l _ g];exact t i l

theorem Reading.test (f : Reading n K C u v a) (h : 1≤n) (k : IsCompact K)
    (b : Simple K n) (e : proj n '' K=ink n) (D : Test G) :
    D (fun _ r => Has C r) ↔ D (fun _ r => fixed n a r) := by
  have w : (fun Y (r : Action G Y) => Has C r)=(fun _ r => fixed n a r) :=
    funext fun _ => funext fun r => propext (f.sections h k b e r)
  rw [w]

end
end HardPetal.Zone
