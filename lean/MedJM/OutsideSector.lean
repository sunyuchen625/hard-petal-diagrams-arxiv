import OutsideDiagram

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

theorem predecessor (g : j<2*n+1) : ∃ m<2*n+1, (m+1)%(2*n+1)=j := by
  cases j with
  | zero => exact ⟨2*n,by omega,Nat.mod_self ..⟩
  | succ j => exact ⟨j,by omega,Nat.mod_eq_of_lt g⟩

theorem radial (a : 0≤t) (b : t≤1) (P O : Plane) : O+t • (P-O)∈segment ℝ O P := by
  rw [segment_eq_image]
  refine ⟨t,⟨a,b⟩,?_⟩
  dsimp only
  rw [smul_sub,sub_smul,one_smul]
  abel

theorem closer {c : ℝ} (h : 0<c) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t ∧ t≤1 ∧ t≤c := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t a b d
  exact ⟨a,(show t<1 from b).le,(show t<c from d).le⟩

namespace Drawing
variable (p : Drawing n K)

theorem both (_h : j<2*n+1) (g : k<2*n+1) (v : (k+1)%(2*n+1)=j) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      p.center+t • p.L j∈p.petal j ∧ p.center+(-t) • p.L j∈p.petal k := by
  obtain ⟨c,w,d⟩ := p.straight k g
  rw [v] at d
  filter_upwards [closer w] with t a
  refine ⟨.inl (.inl (radial a.1.le a.2.1 ..)),.inr ?_⟩
  rw [segment_symm]
  have u : (t/c) • p.R k=(-t) • p.L j := by
    change p.R k=(-c) • p.L j at d
    rw [d,smul_smul,mul_neg,div_mul_cancel₀ _ w.ne']
  rw [←u]
  exact radial (div_nonneg a.1.le w.le) ((div_le_one w).mpr a.2.2) _ _

/-- A third strand cannot cross the sector of a petal. Both of
its rays approach the common point in the exterior of the loop. -/
theorem sector (h : i<2*n+1) (g : j<2*n+1) (v : j≠i) (z : j≠(i+1)%(2*n+1)) :
    0<det (p.L i) (p.L j)*det (p.R i) (p.L j) := by
  obtain ⟨k,b,m⟩ := predecessor g
  have u : i≠k := fun e => z (e ▸ m.symm)
  have f := p.left_ne g
  obtain ⟨c,l⟩ := total f (p.simple i h)
  have a := (nearby l (p.misses h)).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,⟨r,s⟩,⟨q,d⟩,e,_⟩ :=
    (a.and ((p.both g b m).and (closer (show (0:ℝ)<1 by norm_num)))).exists
  have r₁ : p.center+t • p.L j≠p.center := by simpa [smul_eq_zero,f] using e.ne'
  have r₂ : p.center+(-t) • p.L j≠p.center := by simpa [smul_eq_zero,f] using e.ne'
  exact side_det (p.transverse i h j g v.symm) (p.independent h g z.symm)
    (sides f e l (r.trans s.symm) (p.clear i h j g v.symm _ q r₁) (p.clear i h k b u _ d r₂))

end Drawing

end
end HardPetal.Petal.Fill.Outside
