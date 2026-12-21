import SpaceScreen

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

variable {x : S3 R}
theorem height (h : 0<R) (l : x∈screen R) : R≤factor x := by
  have t : 0<width x/R := div_pos l h
  have u : x.val.1/(width x/R) ≤ R := by
    rw [div_le_iff₀ t,mul_div_cancel₀ _ h.ne']
    exact le_max_left ..
  unfold factor;linarith

theorem scale (h : 0<R) (l : x∈screen R) : max R ‖project x‖=factor x := by
  change 0<width x at l
  have e := height h l
  have t := h.trans_le e
  rw [project,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos t l)]
  have g : factor x/width x *‖x.val.2‖ ≤ factor x :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos t l).le).trans_eq
      (div_mul_cancel₀ _ (show 0<width x from l).ne')
  rcases le_total x.val.1 ‖x.val.2‖ with d|d
  · have y : ‖x.val.2‖=width x := (max_eq_right d).symm
    rw [y,div_mul_cancel₀ _ (show 0<width x from l).ne',max_eq_right e]
  have y : width x=x.val.1 := max_eq_left d
  have u : x.val.1/(width x/R)=R := by
    rw [div_eq_iff (div_pos (show 0<width x from l) h).ne',mul_div_cancel₀ _ h.ne',y]
  have w : factor x=R := by unfold factor;linarith
  rw [w] at g ⊢
  rw [max_eq_left g]

theorem gain (h : 0<R) (l : x∈screen R) : weight R (project x)=width x/R := by
  have a : 0<width x/R := div_pos l h
  have b : altitude R (project x)=x.val.1/(width x/R) := by rw [altitude,scale h l,factor];ring
  rw [weight,b,div_eq_iff (h.trans_le (le_max_left ..)).ne',
    mul_max_of_nonneg _ _ a.le,div_mul_cancel₀ _ h.ne',abs_div,abs_of_pos a,
    mul_div_cancel₀ _ a.ne',width,max_right_comm,max_eq_right (le_abs_self x.val.1),boundary]

theorem pack (h : 0<R) (l : x∈screen R) : chart h (project x)=x := by
  have t : 0<width x := l
  have a := h.trans_le (height h l)
  apply Subtype.ext
  change raw R (project x)=x.val
  rw [raw,gain h l,altitude,scale h l]
  apply Prod.ext
  · dsimp only
    rw [factor,sub_sub_cancel,mul_div_cancel₀ _ (div_pos t h).ne']
  dsimp only
  rw [project,smul_smul,show width x/R*(R/factor x)*(factor x/width x)=1 by field_simp,one_smul]

theorem cap_at (h : 0<R) (w : Within R A) : chart h p∈cap R A ↔ p∈A := by
  have a (q) (t : q∈A) : (chart h q).val=(R,q) :=
    top h (by rw [norm_size];exact (w q t).le)
  constructor
  · rintro ⟨e,k⟩
    have r := show chart h p = chart h (chart h p).val.2 from Subtype.ext
      (by rw [a _ k];exact Prod.ext e rfl)
    have d := congrArg project r
    rw [unpack,unpack] at d
    exact d.symm ▸ k
  intro t;change (chart h p).val.1=R ∧ (chart h p).val.2∈A
  rw [a _ t];exact ⟨rfl,t⟩

end
end HardPetal.Space
