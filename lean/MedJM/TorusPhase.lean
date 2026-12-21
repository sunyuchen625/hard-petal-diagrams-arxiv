import TorusSolid

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- The first pass accelerates only on the crossing tiles. The
phases are real lifts. One generator changes the phase by 4. -/
def step (i : ℕ) (y : ℝ) := 2*clip 2 (y-tick i+1)

def phase : ℕ → ℝ → ℝ
  | 0,_ => 0
  | q+1,y => phase q y+step q y

theorem phase_cont (q : ℕ) : Continuous (phase q) := by
  induction q with
  | zero => simp only [phase];exact continuous_const
  | succ n ih =>
    change Continuous (fun y => phase n y+step n y)
    unfold step clip;fun_prop

variable {y : ℝ} {i q : ℕ}
theorem after (h : tick i+1≤y) : step i y=4 := by
  rw [step,right (by norm_num) (by linarith)]; norm_num

theorem prior (h : y≤tick i-1) : step i y=0 := by
  rw [step,left (by linarith)]; ring

theorem through (k : y≤tick i+1) (h : tick i-1≤y) :
    step i y=2*(y-tick i+1) := by
  rw [step,center (by linarith) (by linarith)]

theorem full (h : tick q-3≤y) : phase q y=tick q := by
  induction q with
  | zero => simp [phase]
  | succ q ih =>
    rw [phase,show tick (q+1)=tick q+4 by simp] at *
    rw [ih (by linarith),after (by linarith)]

theorem silent_tail (a : i≤q) (h : y≤tick i-1) : phase q y=phase i y := by
  induction a with
  | refl => rfl
  | @step m g ih =>
    rw [phase,ih,prior (show y≤tick m-1 by linarith [tick_mono g]),add_zero]

theorem flat {i q : ℕ} (a : i≤q) (h : Loom.inter q i y) : phase q y=tick i := by
  by_cases e : i=q
  · subst i
    by_cases b : q=0
    · simp [b,phase]
    · exact full (by simpa [Loom.before,b] using h.1)
  · have v : y≤tick i-1 := by
      have := h.2
      rwa [Loom.untilRow,Loom.high,ite_eq_left (by omega)] at this
    rw [silent_tail a v]
    by_cases b : i=0
    · simp [b,phase]
    · exact full (by simpa [Loom.before,b] using h.1)

theorem across (a : i<q) (m : Loom.slot i y) :
    phase q y=tick i+2*(y-tick i+1) := by
  rw [silent_tail (Nat.succ_le_of_lt a) (by linarith [tick_lt (Nat.lt_succ_self i),m.2])]
  rw [phase,through m.2 m.1,full (by linarith [m.1])]

def oriented (b : Bool) (u : ℝ) := if b then u else -u

theorem oriented_add (b : Bool) (u v : ℝ) :
    oriented b (u+v)=oriented b u+oriented b v := by
  cases b <;> simp [oriented,add_comm]

end
end HardPetal.Torus
