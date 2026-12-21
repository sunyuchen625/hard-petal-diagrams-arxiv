import WarpS3

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

abbrev Pair := ℝ × ℝ

/-- A coordinate chart for a polygonal circle, including the seam. -/
structure Cycle (p : ℝ) where
  eval : ℝ → Pair
  cont : Continuous eval
  loop : eval 0=eval p
  simple : ∀ s t, 0≤s → s<p → 0≤t → t<p → eval s=eval t → s=t

namespace Cycle
variable {p : ℝ} [Fact (0<p)] (c : Cycle p)

def draw : AddCircle p → Pair := AddCircle.liftIco p 0 c.eval

theorem continuous : Continuous c.draw :=
  AddCircle.liftIco_continuous (by simpa using c.loop) c.cont.continuousOn

theorem mark {t : ℝ} (a : 0≤t) (b : t≤p) : c.draw t=c.eval t := by
  rcases b.eq_or_lt with rfl|h
  · rw [AddCircle.coe_period,←AddCircle.coe_zero,c.loop.symm]
    exact AddCircle.liftIco_coe_apply (by simp [show 0<t from Fact.out])
  · exact AddCircle.liftIco_coe_apply (by simp [a,h])

theorem special (x : AddCircle p) : ∃ t : ℝ, 0≤t ∧ t<p ∧ (t:AddCircle p)=x := by
  let u := AddCircle.equivIco p 0 x
  exact ⟨u.val,u.property.1,by simpa using u.property.2,AddCircle.coe_equivIco⟩

theorem inj : Function.Injective c.draw := by
  intro x y
  obtain ⟨s,a,b,rfl⟩ := special x
  obtain ⟨t,d,e,rfl⟩ := special y
  rw [c.mark a b.le,c.mark d e.le]
  intro h
  rw [c.simple _ _ a b d e h]

end Cycle

def clip (width s : ℝ) := max 0 (min width s)

theorem left {a t : ℝ} (h : t≤0) : clip a t=0 :=
  max_eq_left ((min_le_right ..).trans h)

theorem center {a t : ℝ} (l : 0≤t) (h : t≤a) : clip a t=t := by
  rw [clip,min_eq_right h,max_eq_right l]

theorem right {a t : ℝ} (l : 0≤a) (h : a≤t) : clip a t=a := by
  rw [clip,min_eq_left h,max_eq_right l]

theorem clip_cont (a : ℝ) : Continuous (clip a) := by unfold clip;fun_prop

end
end HardPetal.Torus
