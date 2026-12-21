import TorusReturn

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- A real meridian lift on two successive longitudinal circuits.
The second summand vanishes throughout the first circuit, and the
first summand is constant throughout the second. -/
def liftAngle (q : ℕ) (b : Bool) (s : ℝ) :=
  oriented b (phase q (s-4)+phase q (s-period q-4))

def wind (q : ℕ) (b : Bool) := oriented b (tick q)
def count (q : ℕ) (b : Bool) : ℤ := if b then (q:ℤ) else -(q:ℤ)

def track (q : ℕ) (b : Bool) (s : ℝ) : Lon q × Mer :=
  (s,liftAngle q b s)

variable {q k : ℕ} {s : ℝ} {b : Bool}

theorem lift_cont (q : ℕ) (b : Bool) : Continuous (liftAngle q b) := by
  have h := phase_cont q
  unfold liftAngle oriented
  cases b <;> simp <;> fun_prop

theorem track_cont (q : ℕ) (b : Bool) : Continuous (track q b) :=
  (AddCircle.continuous_mk' _).prodMk ((AddCircle.continuous_mk' _).comp (lift_cont q b))

theorem starts {y : ℝ} (h : y≤ -1) (q : ℕ) : phase q y=0 :=
  silent_tail (Nat.zero_le q) (by simpa using h)

theorem running (a : s≤period q) (b : Bool) :
    liftAngle q b s=oriented b (phase q (s-4)) := by
  rw [liftAngle,starts (show s-period q-4≤ -1 by linarith),add_zero]

theorem repeat_angle (h : 0≤s) (a : s≤period q) (b : Bool) :
    liftAngle q b (s+period q)=wind q b+liftAngle q b s := by
  rw [running a b,liftAngle,add_sub_cancel_right,full (q:=q) (by
    unfold period len; linarith [tick_nn q]),oriented_add]
  rfl

theorem start_angle (q : ℕ) (b : Bool) : liftAngle q b 0=0 := by
  rw [running (show 0≤period q from (long_period q).out.le),starts (by norm_num)]
  cases b <;> simp [oriented]

theorem angle_one (q : ℕ) (b : Bool) : liftAngle q b (period q)=wind q b := by
  have h := repeat_angle le_rfl (long_period q).out.le b
  rwa [zero_add,start_angle,add_zero] at h

theorem displacements (q : ℕ) (b : Bool) :
    liftAngle q b 0=0 ∧ liftAngle q b (2*period q)=8*(count q b:ℝ) := by
  refine ⟨start_angle ..,?_⟩
  rw [two_mul,repeat_angle (long_period q).out.le le_rfl,angle_one]
  cases b <;> simp [count,wind,oriented,tick] <;> ring

theorem twice_tick (k : ℕ) : ((tick (2*k):ℝ) : Mer)=0 := by
  apply (AddCircle.coe_eq_zero_iff _).mpr
  exact ⟨k,by rw [zsmul_eq_mul,tick];push_cast;ring⟩

theorem half_turn (k : ℕ) (b : Bool) : ((wind (2*k+1) b:ℝ):Mer)=↑(4:ℝ) := by
  have t : ((tick (2*k+1):ℝ):Mer)=↑(4:ℝ) := by
    rw [tick_add,tick_one,AddCircle.coe_add,twice_tick,zero_add]
  cases b
  · change ((-tick (2*k+1):ℝ):Mer)=_
    rw [AddCircle.coe_neg,t]
    have e : ((4:ℝ) : Mer)+↑(4:ℝ)=0 := by
      rw [←AddCircle.coe_add,show (4:ℝ)+4=8 by norm_num,AddCircle.coe_period]
    exact neg_eq_of_add_eq_zero_left e
  · exact t

theorem change_lane (h : 0≤s) (a : s≤period (2*k+1)) (b : Bool) :
    track (2*k+1) b (s+period (2*k+1))=
      ((s:Lon (2*k+1)),((liftAngle (2*k+1) b s+4:ℝ):Mer)) := by
  simp only [track,repeat_angle h a,AddCircle.coe_add,AddCircle.coe_period,add_zero,half_turn]
  rw [add_comm (↑(4:ℝ):Mer)]

end
end HardPetal.Torus
