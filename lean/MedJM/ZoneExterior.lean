import ZoneInterior

namespace HardPetal.Zone
open AmbientTriangle Set Filter Topology Petal Flat
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

def far (c : ℝ) := {x : Plane | c<‖x‖}

theorem fst : IsLinearMap ℝ (fun p : Plane => p.1) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩
theorem snd : IsLinearMap ℝ (fun p : Plane => p.2) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem far_connected (c : ℝ) : IsConnected (far c) := by
  let l := {p : Plane | p.1< -c}
  let b := {p : Plane | c<p.1}
  let a := {p : Plane | c<p.2}
  let d := {p : Plane | p.2< -c}
  have e : far c=l∪a∪b∪d := by
    ext p
    simp only [l,a,b,d,far,mem_union,mem_ofPred_eq,Prod.norm_def,Real.norm_eq_abs,lt_max_iff,
      lt_abs,lt_neg]
    grind
  rw [e]
  have k : (-c-1,c+1)∈l := by change -c-1< -c;linarith
  have w : (c+1,c+1)∈b := by change c<c+1;linarith
  have g : (c+1,-c-1)∈d := by change -c-1< -c;linarith
  have t : IsPreconnected (l∪a) := IsPreconnected.union _ k (by change c<c+1;linarith)
    (convex_halfSpace_lt fst (-c)).isPreconnected (convex_halfSpace_gt snd c).isPreconnected
  have f : IsPreconnected (l∪a∪b) := t.union _ (.inr (by change c<c+1;linarith)) w
    (convex_halfSpace_gt fst c).isPreconnected
  exact ⟨⟨_,.inr g⟩,f.union _ (.inr (by change c<c+1;linarith)) g
    (convex_halfSpace_lt snd (-c)).isPreconnected⟩

theorem exterior {Z : Set Plane} (k : IsCompact Z) (o : 0∈Z)
    (l : ∀ x∈Z, ∀ r∈Icc (0:ℝ) 1, r • x∈Z) : IsConnected Zᶜ := by
  obtain ⟨c,p,t⟩ := k.isBounded.exists_pos_norm_le
  obtain ⟨⟨w,a⟩,b⟩ := far_connected c
  have g : far c⊆Zᶜ := fun x h e => (t x e).not_gt h
  refine ⟨⟨w,g a⟩,isPreconnected_of_forall w ?_⟩
  intro y h
  have m : 0<‖y‖ := norm_pos_iff.mpr (fun e => h (e.symm ▸ o))
  let s := range fun r : Ici (1:ℝ) => r.val • y
  have j : s⊆Zᶜ := by
    rintro _ ⟨⟨r,u⟩,rfl⟩ f
    have e : 1≤r := u
    have q : 0<r := by linarith
    apply h
    simpa only [inv_smul_smul₀ q.ne'] using l _ f r⁻¹
      ⟨by positivity,inv_le_one_of_one_le₀ e⟩
  let r := 1+c/‖y‖
  have v : 1≤r := le_add_of_nonneg_right (by positivity)
  have u : r • y∈far c := by
    change c<‖r • y‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<r)]
    rw [show r=1+c/‖y‖ from rfl,add_mul,one_mul,div_mul_cancel₀ _ m.ne']
    linarith
  have : PreconnectedSpace (Ici (1:ℝ)) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  exact ⟨_,union_subset g j,.inl a,.inr ⟨⟨1,mem_Ici.mpr le_rfl⟩,one_smul ℝ y⟩,b.union _ u
    ⟨⟨r,v⟩,rfl⟩ (isPreconnected_range (show Continuous
      (fun r : Ici (1:ℝ) => r.val • y) by fun_prop))⟩

end
end HardPetal.Zone
