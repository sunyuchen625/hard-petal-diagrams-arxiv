import CutBoundary

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Boundary
variable {p : Boundary n K}

/-- A sufficient cutting scale. The segments can be much shorter than
the available straight parts at the crossing. -/
structure Clear (p : Boundary n K) (δ : ℝ) : Prop where
  pos : 0<δ
  below : ∀ i<2*n+1, ∀ t, Tip t → δ<p.g.reach i t
  misses : ∀ i<2*n+1, Disjoint (view '' p.g.bridge i δ) (view '' p.rest)

theorem margin (p : Boundary n K) :
    ∃ a>0, ∀ i<2*n+1, ∀ t, Tip t → a≤p.g.reach i t := by
  have f (s : Set ℕ) (m : s⊆slots (2*n+1)) (l : s.Finite) :
      ∃ a>0, ∀ i∈s, ∀ t, Tip t → a≤p.g.reach i t := by
    induction s,l using Set.Finite.induction_on with
    | empty => exact ⟨1,zero_lt_one,fun _ h => h.elim⟩
    | @insert i d _ _ ih =>
      obtain ⟨a,g,h⟩ := ih (subset_trans (subset_insert ..) m)
      have b := m (mem_insert i d)
      refine ⟨min a (min (p.g.reach i 0) (p.g.reach i 1)),
        lt_min g (lt_min (p.g.pos _ b _ (.inl rfl)) (p.g.pos _ b _ (.inr rfl))),?_⟩
      rintro j e t w
      rcases mem_insert_iff.mp e with rfl|k
      · rcases w with rfl|rfl
        · exact le_trans (min_le_right ..) (min_le_left ..)
        exact le_trans (min_le_right ..) (min_le_right ..)
      exact le_trans (min_le_left ..) (h _ k _ w)
  exact f _ Subset.rfl (finite_Iio _)

theorem ball (p : Boundary n K) :
    ∃ ε>0, ∀ a∈p.rest, ε≤‖proj n a‖ := by
  have c := (compact_poly p.rest_poly).image (show Continuous (proj n) by unfold proj;fun_prop)
  have m : (0:Petal.Plane)∈(proj n '' p.rest)ᶜ := by
    rintro ⟨a,u,v⟩
    exact p.away_from_origin u v
  obtain ⟨ε,l,s⟩ := Metric.isOpen_iff.mp c.isClosed.isOpen_compl _ m
  refine ⟨ε,l,fun a u => le_of_not_gt fun h => ?_⟩
  exact (s (show proj n a∈Metric.ball 0 ε by simpa using h)) (mem_image_of_mem _ u)

theorem bounded (n : ℕ) (d : Labels) :
    ∃ M>0, ∀ i<2*n+1, ∀ t∈Icc (0:ℝ) 1, ‖polar n d i 1 t‖ ≤ M := by
  have c : IsCompact (⋃ i∈slots (2*n+1), polar n d i 1 '' Icc (0:ℝ) 1) := by
    apply (finite_Iio (2*n+1)).isCompact_biUnion
    intro i _
    exact isCompact_Icc.image (by unfold polar blend;fun_prop)
  obtain ⟨M,w⟩ := c.isBounded.exists_norm_le
  exact ⟨max 1 M,zero_lt_one.trans_le (le_max_left ..),fun i l t v =>
    (w _ (mem_iUnion₂.mpr ⟨i,l,mem_image_of_mem _ v⟩)).trans (le_max_right ..)⟩

theorem small (p : Boundary n K) : ∃ δ, Clear p δ := by
  obtain ⟨a,u,b⟩ := p.margin
  obtain ⟨ε,w,v⟩ := p.ball
  obtain ⟨M,f,k⟩ := bounded n p.g.d
  obtain ⟨δ,c,x⟩ := exists_between (lt_min u (div_pos w f))
  have j := (lt_div_iff₀ f).mp (lt_min_iff.mp x).2
  refine ⟨δ,c,fun i l t m => (lt_min_iff.mp x).1.trans_le (b i l t m),?_⟩
  intro i l
  apply disjoint_left.mpr
  rintro _ ⟨P,q,rfl⟩ ⟨Q,m,e⟩
  obtain ⟨t,y,h,_⟩ := p.g.bridge_view q
  have a' : polar n p.g.d i δ t=δ • polar n p.g.d i 1 t := by simp [polar]
  have s := v Q m
  rw [view_proj n e,h,a',norm_smul,Real.norm_of_nonneg c.le] at s
  exact j.not_ge (s.trans (mul_le_mul_of_nonneg_left (k i l t y) c.le))

end Boundary

end
end HardPetal.Petal.Fill.Cut
