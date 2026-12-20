import AmbientTriangle

/-! The one-variable step for the five inequalities arising from two
lifted segments. A strict constraint at either end precludes equality. -/
namespace HardPetal.Vertical
noncomputable section

variable {A : Type}

theorem between_finite (low high : Finset A) (v : A → ℝ) (strict : A → Prop)
    (compat : ∀ a∈low, ∀ b∈high, v a≤v b ∧ ((strict a ∨ strict b) → v a<v b)) :
    ∃ t : ℝ, (∀ a∈low, v a≤t ∧ (strict a → v a<t)) ∧
      (∀ b∈high, t≤v b ∧ (strict b → t<v b)) := by
  by_cases l : low.Nonempty
  · obtain ⟨a,ha,largest⟩ := low.exists_max_image v l
    by_cases h : high.Nonempty
    · obtain ⟨b,hb,smallest⟩ := high.exists_min_image v h
      refine ⟨(v a+v b)/2,?_,?_⟩
      · intro x hx
        have u := largest x hx
        have z := compat x hx b hb
        exact ⟨by linarith [z.1], fun st => by linarith [z.2 (.inl st)]⟩
      · intro y hy
        have u := smallest y hy
        have z := compat a ha y hy
        exact ⟨by linarith [z.1], fun st => by linarith [z.2 (.inr st)]⟩
    · refine ⟨v a+1,?_,fun b hb => (h ⟨b,hb⟩).elim⟩
      intro x hx; have := largest x hx
      exact ⟨by linarith, fun _ => by linarith⟩
  · by_cases h : high.Nonempty
    · obtain ⟨b,hb,smallest⟩ := high.exists_min_image v h
      refine ⟨v b-1,fun a ha => (l ⟨a,ha⟩).elim,?_⟩
      intro y hy; have := smallest y hy
      exact ⟨by linarith, fun _ => by linarith⟩
    · exact ⟨0,fun a ha => (l ⟨a,ha⟩).elim,fun b hb => (h ⟨b,hb⟩).elim⟩

/-- The last coordinate records the weight of the sole strict inequality,
positivity of the vertical slope. The first four are endpoint weights. -/
abbrev Weights := Fin 5 → ℝ
abbrev Form := Weights →ₗ[ℝ] ℝ
def Positive (w : Weights) := ∀ i, 0≤w i
def Good (w : Weights) (r : ℝ) := 0≤r ∧ (0<w 4 → 0<r)
def join (a : Form) (u v : Weights) : Weights := (-a v) • u + a u • v

theorem join_apply (a g : Form) (u v : Weights) :
    g (join a u v)=(-a v)*g u + a u*g v := by
  simp [join,map_add,map_smul]

theorem pivot (a g : Form) (l : List Weights) (pos : ∀ w∈l, Positive w)
    (flat : ∀ w∈l, a w=0 → Good w (g w))
    (step : ∀ u∈l, ∀ v∈l, 0<a u → a v<0 → Good (join a u v) (g (join a u v))) :
    ∃ t : ℝ, ∀ w∈l, Good w (t*a w + g w) := by
  classical
  let L := l.toFinset.filter (fun w => 0<a w)
  let H := l.toFinset.filter (fun w => a w<0)
  let cut (w : Weights) := -(g w)/(a w)
  have lc {w} : w∈L ↔ w∈l ∧ 0<a w := by simp [L]
  have hc {w} : w∈H ↔ w∈l ∧ a w<0 := by simp [H]
  have comp : ∀ u∈L, ∀ v∈H, cut u ≤ cut v ∧ ((0<u 4 ∨ 0<v 4) → cut u<cut v) := by
    intro u hu v hv
    obtain ⟨mu,gu⟩ := lc.mp hu
    obtain ⟨mv,gv⟩ := hc.mp hv
    have z := step u mu v mv gu gv
    rw [join_apply] at z
    have e : cut v = g v / (-a v) := by simp [cut,div_neg,neg_div]
    have av := neg_pos.mpr gv
    rw [e]
    constructor
    · exact (div_le_div_iff₀ gu av).mpr (by linarith [z.1])
    · intro h
      have hs : 0 < join a u v 4 := by
        simp only [join,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rcases h with h|h
        · exact add_pos_of_pos_of_nonneg (mul_pos av h) (mul_nonneg gu.le (pos v mv 4))
        · exact add_pos_of_nonneg_of_pos (mul_nonneg av.le (pos u mu 4)) (mul_pos gu h)
      exact (div_lt_div_iff₀ gu av).mpr (by linarith [z.2 hs])
  obtain ⟨t,lo,hi⟩ := between_finite L H cut (fun w => 0<w 4) comp
  refine ⟨t,?_⟩
  intro w hw
  rcases lt_trichotomy 0 (a w) with h|h|h
  · obtain ⟨e,k⟩ := lo w (lc.mpr ⟨hw,h⟩)
    exact ⟨by linarith [(div_le_iff₀ h).mp e],fun s => by linarith [(div_lt_iff₀ h).mp (k s)]⟩
  · rw [←h,mul_zero,zero_add]
    exact flat w hw h.symm
  · obtain ⟨e,k⟩ := hi w (hc.mpr ⟨hw,h⟩)
    exact ⟨by linarith [(le_div_iff_of_neg h).mp e],fun s => by linarith [(lt_div_iff_of_neg h).mp (k s)]⟩

end
end HardPetal.Vertical
