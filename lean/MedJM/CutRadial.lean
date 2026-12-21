import CutPolar

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

structure Loc (n i : ℕ) (δ r t : ℝ) : Prop where
  index : i<2*n+1
  positive : 0<r
  across : t∈Icc (0:ℝ) 1
  on : r=δ ∨ Tip t

theorem Loc.agree (h : 1≤n) (p : Pencil n d) (a : Loc n i δ r t) (c : 0<δ) :
    relation n d (slope n) (n+(polar n d i r t).2/δ)
      ((polar n d i r t).1/δ) (ray n i (r/δ) t).1 := by
  suffices relation n d (slope n) (n+(polar n d i (r/δ) t).2)
      (polar n d i (r/δ) t).1 (ray n i (r/δ) t).1 by
    simpa only [scale] using this
  rcases a.on with e|e
  · rw [e,div_self c.ne']
    exact on_rim h a.index p a.across
  exact on_arm h a.index p e _

theorem Loc.unique (h : 1≤n) (p : Pencil n d) (c : 0<δ)
    (a : Loc n i δ r t) (b : Loc n j δ s u)
    (g : polar n d i r t=polar n d j s u) : i=j ∧ r=s ∧ t=u := by
  have f := a.agree h p c
  have k := b.agree h p c
  rw [g] at f
  have e : ray n i (r/δ) t=ray n j (s/δ) u := by
    refine Prod.ext (le_antisymm ((relation_le p (pencil n) f k).mp le_rfl)
      ((relation_le p (pencil n) k f).mp le_rfl)) ?_
    change (polar n d i (r/δ) t).2 = (polar n d j (s/δ) u).2
    rw [scale,scale,g]
  obtain ⟨m,o,z⟩ := radial h a.index b.index (div_pos a.positive c) (div_pos b.positive c)
    a.across.1 a.across.2 b.across.1 b.across.2 e
  exact ⟨m,(div_left_inj₀ c.ne').mp o,z⟩

theorem Loc.off (h : 1≤n) (p : Pencil n d) (c : 0<δ)
    (a : Loc n i δ r t) : polar n d i r t≠0 := by
  intro g
  have f := a.agree h p c
  have k := on_arm h a.index p (show Tip 0 from .inl rfl) 0
  rw [g] at f
  simp only [Prod.fst_zero,Prod.snd_zero,zero_div,add_zero] at f
  simp only [polar,zero_mul,add_zero,ray_zero,Prod.fst_zero] at k
  refine ray_ne h a.index (div_pos a.positive c) t (Prod.ext ?_ ?_)
  · exact le_antisymm ((relation_le p (pencil n) f k).mp le_rfl)
      ((relation_le p (pencil n) k f).mp le_rfl)
  change (polar n d i (r/δ) t).2 = 0
  simp [scale,g]


end
end HardPetal.Petal.Fill.Cut
