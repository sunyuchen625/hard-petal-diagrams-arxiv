import TorusSlope

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- A change in meridional speed can be performed on the entire
torus. The displacement is a single-valued real function on the
longitude, so its total rotation over one circuit is zero. -/
def rate (q : ℕ) (b : Bool) := wind q b / period q
def offset (q : ℕ) (b : Bool) (s : ℝ) := liftAngle q b s-rate q b*s
def delta (q : ℕ) (b : Bool) := AddCircle.liftIco (period q) 0 (offset q b)

variable {q : ℕ} {b : Bool} {s : ℝ}

theorem rate_period (q : ℕ) (b : Bool) : rate q b*period q=wind q b :=
  div_mul_cancel₀ _ (long_period q).out.ne'

theorem periodic_shift (q : ℕ) (b : Bool) : offset q b 0=offset q b (period q) := by
  simp only [offset,start_angle,angle_one,rate_period,mul_zero,sub_self]

theorem delta_cont (q : ℕ) (b : Bool) : Continuous (delta q b) := by
  apply AddCircle.liftIco_continuous (by simpa only [zero_add] using periodic_shift q b)
  exact ((lift_cont q b).sub (continuous_const.mul continuous_id)).continuousOn

theorem first_delta (a : 0≤s) (h : s≤period q) (b : Bool) :
    delta q b s=offset q b s := by
  rcases h.eq_or_lt with rfl|p
  · rw [AddCircle.coe_period,←periodic_shift,←AddCircle.coe_zero]
    exact AddCircle.liftIco_coe_apply (by simp [(long_period q).out])
  · exact AddCircle.liftIco_coe_apply (by simp [a,p])

theorem all_delta (a : 0≤s) (h : s≤2*period q) (b : Bool) :
    delta q b s=offset q b s := by
  rcases le_total s (period q) with p|p
  · exact first_delta a p _
  let t := s-period q
  have l : 0≤t := by unfold t; linarith
  have r : t≤period q := by unfold t; linarith
  change delta q b s=_
  have m : t+period q=s := sub_add_cancel ..
  rw [←m,AddCircle.coe_add,AddCircle.coe_period,add_zero,first_delta l r,offset,offset,
    repeat_angle l r,mul_add,rate_period]
  ring

abbrev Parameters (q : ℕ) := Lon q × Mer
abbrev Cylinder (q : ℕ) := ℝ × Parameters q

def twist (q : ℕ) (b : Bool) (z : Cylinder q) : Cylinder q :=
  (z.1,z.2.1,z.2.2+↑(z.1*delta q b z.2.1))

def untwist (q : ℕ) (b : Bool) (z : Cylinder q) : Cylinder q :=
  (z.1,z.2.1,z.2.2-↑(z.1*delta q b z.2.1))

def shear (q : ℕ) (b : Bool) : Cylinder q ≃ₜ Cylinder q where
  toFun := twist q b
  invFun := untwist q b
  left_inv x := by simp [twist,untwist]
  right_inv x := by simp [twist,untwist]
  continuous_toFun := by
    have h := delta_cont q b
    unfold twist
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add ((AddCircle.continuous_mk' _).comp
        (continuous_fst.mul (h.comp (continuous_fst.comp continuous_snd))))))
  continuous_invFun := by
    have h := delta_cont q b
    unfold untwist
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).sub ((AddCircle.continuous_mk' _).comp
        (continuous_fst.mul (h.comp (continuous_fst.comp continuous_snd))))))

theorem start (q : ℕ) (b : Bool) (x : Parameters q) : shear q b (0,x)=(0,x) := by
  change twist q b (0,x)=_
  simp [twist]

theorem end_point (a : 0≤s) (h : s≤2*period q) (b : Bool) :
    shear q b (1,↑s,↑(rate q b*s))=(1,track q b s) := by
  change twist q b (1,↑s,↑(rate q b*s))=_
  simp only [twist,one_mul,all_delta a h,offset,track,←AddCircle.coe_add,add_sub_cancel]

end
end HardPetal.Torus
