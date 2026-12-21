import OutsideReturn

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

theorem escape {E : Set Plane} (k : P≠O)
    (a : ∀ t : ℝ, 1≤t → O+t • (P-O)∉E) : exterior E P := by
  let d := P-O
  let f := fun t : ℝ => O+t • d
  have w : 0<‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr k)
  have u : Continuous f := by unfold f; fun_prop
  refine ⟨f '' Ici 1,⟨1,show (1:ℝ)≤1 from le_rfl,by simp [f,d]⟩,
    isPreconnected_Ici.image _ u.continuousOn,disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨t,b,rfl⟩
    exact a t b
  intro r
  let t := max 1 ((r+‖O‖+1)/‖d‖)
  have b : 1≤t := le_max_left ..
  have h : (r+‖O‖+1)≤t*‖d‖ := (div_le_iff₀ w).mp (le_max_right ..)
  refine ⟨_,⟨t,b,rfl⟩,?_⟩
  have v : ‖t • d‖≤‖f t‖+‖O‖ := by simpa [f] using norm_sub_le (f t) O
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<t)] at v
  linarith

theorem down {t : ℝ} (a : 1≤t) (g : t • P ∈ Petal.sector n i) :
    P∈Petal.sector n i := by
  have l : 0<t := by linarith
  rw [triangles] at g ⊢
  obtain ⟨u,v,b,c,w,h⟩ := g
  refine ⟨u/t,v/t,div_nonneg b l.le,div_nonneg c l.le,?_,?_⟩
  · rw [←add_div]
    exact (div_le_one l).mpr (w.trans a)
  apply_fun (fun q => t⁻¹ • q) at h
  simpa only [inv_smul_smul₀ l.ne',smul_add,smul_smul,div_eq_inv_mul] using h

theorem sheltered (h : P-O∈Petal.sector n j) (c : 1≤n)
    (a : i<2*n+1) (b : j<2*n+1) (g : i≠j) (k : P≠O)
    {E : Set Plane} (l : ∀ Q∈E, Q-O∈Petal.sector n i) : exterior E P := by
  apply escape k
  intro t m e
  have d := l _ e
  rw [add_sub_cancel_left] at d
  have z : P-O ∈ Petal.sector n i ∩ Petal.sector n j := ⟨down m d,h⟩
  rw [Petal.no_nesting c a b g] at z
  exact k (sub_eq_zero.mp z)

end
end HardPetal.Petal.Fill.Outside
