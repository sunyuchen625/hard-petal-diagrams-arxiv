import ZoneBarycentric

namespace HardPetal.Zone
open AmbientTriangle Set Filter Topology Petal Flat
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

theorem within (h : 1≤n) (l : i<2*n+1) : inner n i⊆sector n i := by
  intro p a
  have e := orientation h l
  obtain ⟨⟨b,c⟩,d⟩ := a
  rw [triangles]
  exact ⟨_,_,div_nonneg c.le e.le,div_nonneg b.le e.le,
    by rw [←add_div,div_le_one e,add_comm];exact d.le,recover e p⟩

theorem central (n i : ℕ) : (0:Plane)∈sector n i :=
  ⟨0,⟨le_rfl,zero_le_one⟩,0,⟨le_rfl,zero_le_one⟩,(ray_zero ..).symm⟩

theorem noncentral (v : x∈inner n i) : x≠0 := by
  rintro rfl
  have a := v.1.1
  simp [det] at a

theorem exclusive (h : 1≤n) (l : i<2*n+1) (k : j<2*n+1)
    (a : x∈inner n i) (b : x∈sector n j) : i=j := by
  by_contra e
  have v : x∈sector n i ∩ sector n j := ⟨within h l a,b⟩
  rw [no_nesting h l k e] at v
  exact noncentral a v

theorem outer_sub (n i : ℕ) : outline n i ⊆ sector n i := by
  rintro _ ⟨r,t,⟨a,b,c,d,_⟩,rfl⟩
  exact ⟨r,⟨a,b⟩,t,⟨c,d⟩,rfl⟩

theorem border_iff (h : 1≤n) (l : i<2*n+1) :
    x∈outline n i ↔ x∈sector n i ∧ x∉inner n i := by
  constructor
  · intro a
    refine ⟨outer_sub _ _ a,?_⟩
    obtain ⟨r,t,⟨_,_,_,_,w⟩,rfl⟩ := a
    rw [inner_at h l]
    grind
  rintro ⟨⟨r,⟨a,b⟩,t,⟨c,d⟩,rfl⟩,m⟩
  rw [inner_at h l] at m
  rcases a.eq_or_lt with rfl|g
  · exact ⟨0,0,⟨le_rfl,zero_le_one,le_rfl,zero_le_one,.inl rfl⟩,by rw [ray_zero,ray_zero]⟩
  exact ⟨r,t,⟨a,b,c,d,by grind⟩,rfl⟩

theorem lin_l (x : Plane) : IsLinearMap ℝ (det x) := by
  constructor <;> intros <;> simp [det] <;> ring
theorem lin_r (x : Plane) : IsLinearMap ℝ (fun y => det y x) := by
  constructor <;> intros <;> simp [det] <;> ring

theorem convex_turn (x y : Plane) : Convex ℝ (turn x y) :=
  (convex_halfSpace_gt (lin_l x) 0).inter (convex_halfSpace_gt (lin_r y) 0)

theorem convex_inner (n i : ℕ) : Convex ℝ (inner n i) := by
  apply (convex_turn ..).inter
  apply convex_halfSpace_lt
  constructor <;> intros <;> simp [det] <;> ring

theorem open_turn (x y : Plane) : IsOpen (turn x y) :=
  (isOpen_lt (continuous_const (y:=(0:ℝ))) (show Continuous (det x) by unfold det;fun_prop)).inter
    (isOpen_lt (continuous_const (y:=(0:ℝ))) (show Continuous (fun z => det z y) by unfold det;fun_prop))

theorem open_inner (n i : ℕ) : IsOpen (inner n i) :=
  (open_turn ..).inter (isOpen_lt (by unfold det;fun_prop) continuous_const)

end
end HardPetal.Zone
