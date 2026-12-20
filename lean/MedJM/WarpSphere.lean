import WarpLemma

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

namespace CompactSphere
open Cutoff

/-- Use the polyhedral sphere
in the ordinary product metric on four real coordinates. -/
abbrev S3 (R : ℝ) := ↥(Metric.sphere (0:W) R)
abbrev Track (R : ℝ) := ℝ × S3 R

theorem sphere_iff {R z : ℝ} {p : V} :
    (z,p)∈Metric.sphere (0:W) R ↔ max |z| (size p)=R := by
  simp [Prod.norm_def,size]

theorem far_iff {R : ℝ} {p : V} : p∈far R ↔ R≤size p := by
  simp only [far,mem_ofPred_eq,size,le_max_iff]

variable {R : ℝ} {A B : Set V}

def anchor (R : ℝ) (F : W → W) := ∀ t : ℝ, ∀ p : V, R≤size p → F (t,p)=(t,p)

theorem inverse {F : W ≃ₜ W} (h : anchor R F) : anchor R F.symm :=
  fun t p a => F.symm_apply_eq.mpr (h t p a).symm

theorem interior {F : W ≃ₜ W} (h : anchor R F) (t : ℝ) (p : V) (a : size p<R) :
    size (F (t,p)).2<R := by
  by_contra! k
  have e := inverse h (F (t,p)).1 (F (t,p)).2 k
  have m : (t,p)=F (t,p) := (F.symm_apply_apply _).symm.trans e
  exact a.not_ge (by rwa [←m] at k)

theorem sphere_mem {F : W ≃ₜ W} (h : anchor R F) (t : ℝ) (x : S3 R) :
    (x.val.1,(F (t,x.val.2)).2)∈Metric.sphere (0:W) R := by
  obtain ⟨⟨z,p⟩,m⟩ := x
  rw [sphere_iff] at m ⊢
  change max |z| (size (F (t,p)).2)=R
  rcases lt_or_ge (size p) R with c|c
  · have a : |z|=R := by grind
    rw [a,max_eq_left (interior h t p c).le]
  · rw [h _ _ c];exact m

def top {F : W ≃ₜ W} (h : anchor R F) (x : Track R) : S3 R :=
  ⟨(x.2.val.1,(F (x.1,x.2.val.2)).2),sphere_mem h x.1 x.2⟩

def run {F : W ≃ₜ W} (h : anchor R F) (x : Track R) : Track R :=
  (x.1,if 0≤x.2.val.1 then top h x else x.2)

theorem seam {F : W ≃ₜ W} (h : anchor R F) (x : Track R) (e : 0=x.2.val.1) :
    top h x=x.2 := by
  have m : max |x.2.val.1| (size x.2.val.2)=R := sphere_iff.mp x.2.property
  have n : 0≤size x.2.val.2 := (abs_nonneg _).trans (le_max_left ..)
  rw [←e,abs_zero,max_eq_right n] at m
  apply Subtype.ext
  change (x.2.val.1,(F (x.1,x.2.val.2)).2)=x.2.val
  rw [h _ _ m.ge]

theorem run_cont {F : W ≃ₜ W} (h : anchor R F) : Continuous (run h) := by
  have k : Continuous (top h) := by
    unfold top
    fun_prop
  exact continuous_fst.prodMk (continuous_if_le continuous_const
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    k.continuousOn continuous_snd.continuousOn (seam h))

theorem reversed {F : W ≃ₜ W} (h : anchor R F) (e : ∀ w, (F w).1=w.1) :
    Function.LeftInverse (run (inverse h)) (run h) := by
  rintro ⟨t,x⟩
  by_cases k : 0≤x.val.1
  · have m : 0≤(top h (t,x)).val.1 := k
    simp only [run,ite_eq_left k,ite_eq_left m,Prod.mk.injEq,true_and]
    apply Subtype.ext
    exact Prod.ext rfl (unroll e _ _)
  · simp [run,k]

def act {F : W ≃ₜ W} (h : anchor R F) (e : ∀ w, (F w).1=w.1) :
    Track R ≃ₜ Track R :=
  ⟨⟨_,_,reversed h e,reversed (inverse h) (invLevel F e)⟩,run_cont h,run_cont (inverse h)⟩

end CompactSphere

end
end HardPetal.Warp
