import Directions
import LocalBoxes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def vx : Dir → ℝ | .E => 1 | .W => -1 | _ => 0
def vy : Dir → ℝ | .N => 1 | .S => -1 | _ => 0
def delta : ℝ := 1/8
def lc (p : XY) (a b : Dir) (u v : ℝ) : Plane :=
  ((p.1:ℝ)+u*vx a+v*vx b,(p.2:ℝ)+u*vy a+v*vy b)
def readAlong (p : XY) (a b : Dir) (q : Plane) : ℝ :=
  let X := if a=b then vx a else vx a+vx b
  let Y := if a=b then vy a else vy a+vy b
  X*(q.1-(p.1:ℝ))+Y*(q.2-(p.2:ℝ))
theorem read_lc (p : XY) {a b : Dir} (h : b≠opposite a) (u v : ℝ) :
    readAlong p a b (lc p a b u v)=u+v := by
  cases a <;> cases b <;> simp_all [readAlong,lc,vx,vy,opposite] <;> ring
def leftC (s : ℝ) := -delta*(1-s)^2
def rightC (s : ℝ) := delta*s^2
def rounding (p : XY) (a b : Dir) (s : ℝ) := lc p a b (leftC s) (rightC s)
def velocity (a b : Dir) (s : ℝ) : Plane :=
  (2*delta*((1-s)*vx a+s*vx b),2*delta*((1-s)*vy a+s*vy b))
theorem round_read (p : XY) {a b : Dir} (h : b≠opposite a) (s : ℝ) :
    readAlong p a b (rounding p a b s)=delta*(2*s-1) := by
  rw [rounding,read_lc p h]; unfold leftC rightC; ring
theorem round_inj (p : XY) {a b : Dir} (h : b≠opposite a) : Function.Injective (rounding p a b) := by
  intro s t e
  have g:=congrArg (readAlong p a b) e
  simp only [round_read p h,delta] at g
  linarith
private theorem scalarVelocity (P d f s : ℝ) :
    HasDerivAt (fun t=>P+leftC t*d+rightC t*f) (2*delta*((1-s)*d+s*f)) s := by
  have hL := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).pow 2).const_mul (-delta)
  have hR := ((hasDerivAt_id s).pow 2).const_mul delta
  convert ((hasDerivAt_const s P).add (hL.mul_const d)).add (hR.mul_const f) using 1 <;>
    (try funext t) <;> dsimp [leftC,rightC] <;> ring
theorem round_velocity (p : XY) (a b : Dir) (s : ℝ) :
    HasDerivAt (rounding p a b) (velocity a b s) s :=
  (scalarVelocity p.1 (vx a) (vx b) s).prodMk (scalarVelocity p.2 (vy a) (vy b) s)
theorem speed_nonzero {a b : Dir} (h : b≠opposite a) (s : ℝ) : velocity a b s≠0 := by
  intro g
  have hx := congrArg Prod.fst g
  have hy := congrArg Prod.snd g
  cases a <;> cases b <;> simp_all [velocity,opposite,vx,vy,delta] <;> linarith
theorem ports (p : XY) (a b : Dir) :
    rounding p a b 0=lc p a b (-delta) 0 ∧ rounding p a b 1=lc p a b 0 delta ∧
    velocity a b 0=(2*delta*vx a,2*delta*vy a) ∧ velocity a b 1=(2*delta*vx b,2*delta*vy b) := by
  simp [rounding,leftC,rightC,velocity]
theorem roundInside (p : XY) (a b : Dir) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    rounding p a b s∈square p := by
  have hu := hs.1; have hv := hs.2
  have h₁ : 0≤(1-s)^2 := sq_nonneg _
  have h₂ : 0≤s^2 := sq_nonneg _
  have h₃ : (1-s)^2+s^2≤1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hv)]
  cases a <;> cases b <;> simp [rounding,lc,leftC,rightC,square,vx,vy,delta,abs_lt] <;>
    (repeat' constructor) <;> nlinarith
end
end PetalProjection
