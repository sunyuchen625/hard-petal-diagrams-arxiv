import AngularRim

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

theorem near_ray (h : 1≤n) (l : i<N n) (r t : ℝ) (a : ‖ray n i r t‖<1/4) : r<1 := by
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt] at a
  by_contra! b
  rcases Petal.parity l with rfl|⟨j,m,rfl|rfl⟩
  · rw [top_ray] at a
    have c : (1:ℝ) ≤ n := by exact_mod_cast h
    nlinarith [show r*(n/2)<1/4 from a.1.2]
  · rw [left_ray m] at a
    have c : (j:ℝ)+1≤n := by exact_mod_cast m
    nlinarith [show -(1/4)<r*(j-n) from a.2.1]
  rw [right_ray m] at a
  nlinarith [show r*(1+j)<1/4 from a.2.2,Nat.cast_nonneg (α:=ℝ) j]

theorem inner_near (h : 1≤n) (l : k<N n) (p : x∈gap n (2*k)) (a : ‖x‖<1/4) :
    x∈inner n (slot n k) := by
  let i := slot n k
  have e := orientation h (inside n k)
  have s : 0<size n k := by linarith [large n k]
  obtain ⟨u,v⟩ := p
  rw [to_odd l] at v
  have c : 0<det (tip n i 0) x := by rw [rim l |>.1,det_left];exact mul_pos s u
  have d : 0<det x (tip n i 1) := by rw [rim l |>.2,det_right];exact mul_pos s v
  let q := det x (tip n i 1)/det (tip n i 0) (tip n i 1)
  let w := det (tip n i 0) x/det (tip n i 0) (tip n i 1)
  have g : 0<q := div_pos d e
  have f : 0<w := div_pos c e
  have b : 0<q+w := add_pos g f
  have m : x=ray n i (q+w) (w/(q+w)) := by
    rw [ray_eq,mul_one_sub,mul_div_cancel₀ _ b.ne',add_sub_cancel_right]
    exact recover e x
  rw [m]
  rw [m] at a
  exact (inner_at h (inside n k) ..).mpr ⟨b,near_ray h (inside n k) _ _ a,div_pos f b,
    (div_lt_one b).mpr (by linarith)⟩

theorem cone (h : 1≤n) (l : k<N n) : sector n (slot n k) ⊆ wedge n (2*k) := by
  intro x p
  rw [triangles] at p
  obtain ⟨a,b,g,f,_,rfl⟩ := p
  rw [wedge,to_odd l,mem_ofPred_eq]
  have s : 0<size n k := by linarith [large n k]
  have w := orientation h (inside n k)
  constructor
  · rw [←mul_nonneg_iff_of_pos_left s,←det_left,←(rim l).1,(coordinates ..).1]
    exact mul_nonneg f w.le
  rw [←mul_nonneg_iff_of_pos_left s,←det_right,←(rim l).2,(coordinates ..).2]
  exact mul_nonneg g w.le

theorem empty (h : 1≤n) (l : k<N n) (p : x∈gap n (2*k+1)) :
    x∈Zone.outside n := by
  intro m
  obtain ⟨i,g,v⟩ := petals_iff.mp m
  obtain ⟨j,r,rfl⟩ := slots g
  have w := away h (odd l) (even r) p (cone h r v)
  omega

theorem parity (l : i<L n) : ∃ k<N n, i=2*k ∨ i=2*k+1 := by
  unfold L N at *
  exact ⟨i/2,by omega,by omega⟩

theorem clean (h : 1≤n) (l : i<L n) (p : x∈gap n i) (a : ‖x‖<1/4) : x∉ink n := by
  rw [blank h]
  obtain ⟨k,g,rfl|rfl⟩ := parity l
  · exact .inr ⟨_,inside n k,inner_near h g p a⟩
  exact .inl (empty h g p)

end
end HardPetal.Angular
