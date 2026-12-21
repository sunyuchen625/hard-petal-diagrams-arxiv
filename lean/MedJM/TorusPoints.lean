import TorusPhase

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section


def single (q : ℕ) (p : Pair) (t : ℝ) := place q p (around (t:Mer))
def two (q : ℕ) (p : Pair) (t : ℝ) : Set V :=
  {single q p t,single q p (t+4)}

theorem cycle8 (t : ℝ) : ((t+8:ℝ) : Mer)=(t:Mer) := by
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

theorem fourth_turn (q : ℕ) (p : Pair) (t : ℝ) : two q p (t+4)=two q p t := by
  rw [two,two,show t+4+4=t+8 by ring]
  simp only [single,cycle8]
  exact pair_comm ..

theorem skip_period (q : ℕ) (p : Pair) (t : ℝ) (i : ℕ) (b : Bool) :
    two q p (oriented b (tick i+t))=two q p (oriented b t) := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [show tick (j+1)+t=tick j+t+4 by rw [tick_add,tick_one];ring,oriented_add]
    cases b
    · have h := fourth_turn q p (oriented false (tick j+t)+oriented false 4)
      rw [show oriented false (tick j+t)+oriented false 4+4=oriented false (tick j+t) by
        simp [oriented]] at h
      exact h.symm.trans ih
    · exact (fourth_turn ..).trans ih

theorem parked (q : ℕ) (p : Pair) (i : ℕ) (b : Bool) :
    two q p (oriented b (tick i)) = {(0,p),(2,p)} := by
  have e := skip_period q p 0 i b
  rw [add_zero,show oriented b 0=0 by cases b <;> simp [oriented]] at e
  rw [e,two,zero_add]
  have a : around (↑(0:ℝ))=(2,0) :=
    (meridian.mark le_rfl (by norm_num)).trans (first le_rfl (by norm_num))
  have d : around (↑(4:ℝ))=(0,0) := by
    rw [around,meridian.mark (by norm_num) (by norm_num)]
    change rim 4=_
    norm_num [rim,clip]
  simp only [single,a,d,place,layer,expand_zero,Prod.mk.eta]
  exact pair_comm ..

variable {q : ℕ} {y t : ℝ}

theorem active (a : -3≤y) (b : y≤tick q-1) (l : 0≤t) (r : t≤8) :
    single q (y,1) t=((rim t).1,y,1-(rim t).2) := by
  have k := (in_rim (t:Mer)).1
  rw [around,meridian.mark l r] at k
  change rectangle (rim t) at k
  rw [single,around,meridian.mark l r]
  change place q _ (rim t)=_
  rw [place,layer,expand_middle k.2.2.1 (by linarith : -4+1≤y) b,
    expand_left (by norm_num : (1:ℝ)+1≤2) k.2.2.1 k.2.2.2]

end
end HardPetal.Torus
