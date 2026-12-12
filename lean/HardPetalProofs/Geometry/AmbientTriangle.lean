import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace AmbientTriangle
noncomputable section
abbrev V := ℝ × ℝ × ℝ
abbrev W := ℝ × V

/-- Scalar lattice expressions in the four affine coordinates. Each min or max
subdivides each common polyhedral cell by a single affine halfspace. -/
inductive PL : (W → ℝ) → Prop
| c (a : ℝ) : PL (fun _ => a)
| time : PL (fun u => u.1)
| x : PL (fun u => u.2.1)
| y : PL (fun u => u.2.2.1)
| z : PL (fun u => u.2.2.2)
| add {f g} : PL f → PL g → PL (fun u => f u + g u)
| scale (a : ℝ) {f} : PL f → PL (fun u => a * f u)
| lo {f g} : PL f → PL g → PL (fun u => min (f u) (g u))
| hi {f g} : PL f → PL g → PL (fun u => max (f u) (g u))
theorem PL.cont {f} (h : PL f) : Continuous f := by
  induction h with
  | c => exact continuous_const
  | time => exact continuous_fst
  | x => exact continuous_fst.comp continuous_snd
  | y => exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  | z => exact continuous_snd.comp (continuous_snd.comp continuous_snd)
  | add _ _ a b => exact a.add b
  | scale _ _ a => exact continuous_const.mul a
  | lo _ _ a b => exact a.min b
  | hi _ _ a b => exact a.max b
theorem PL.neg {f} (h : PL f) : PL (fun u => -f u) := by simpa using h.scale (-1)
theorem PL.sub {f g} (a : PL f) (b : PL g) : PL (fun u => f u-g u) := by simpa [sub_eq_add_neg] using a.add b.neg
theorem PL.abs {f} (h : PL f) : PL (fun u => |f u|) := by simpa [abs_eq_max_neg] using h.hi h.neg

def tent (K x z : ℝ) := max 0 (1-|x|-K*|z|)
def height (t g : ℝ) := min (max 0 t) g
def push (a h g y : ℝ) := max y (min (y+h) (min (a*y+g) (a⁻¹*y+g)))
def pull (a h g v : ℝ) := min v (max (v-h) (max (a⁻¹*(v-g)) (a*(v-g))))

theorem scale_le {a x y : ℝ} (ha : 0<a) : a*x ≤ y ↔ x ≤ a⁻¹*y := by
  rw [← le_div_iff₀' ha, div_eq_inv_mul]
theorem le_scale {a x y : ℝ} (ha : 0<a) : y ≤ a*x ↔ a⁻¹*y ≤ x := by
  rw [← div_le_iff₀' ha, div_eq_inv_mul]

theorem push_le {a : ℝ} (ha : 0<a) (h g y v : ℝ) :
    push a h g y ≤ v ↔ y ≤ pull a h g v := by
  simp only [push,pull,max_le_iff,min_le_iff,le_min_iff,le_max_iff,
    ← le_sub_iff_add_le, scale_le ha,scale_le (inv_pos.mpr ha),inv_inv]
theorem le_push {a : ℝ} (ha : 0<a) (h g y v : ℝ) :
    v ≤ push a h g y ↔ pull a h g v ≤ y := by
  simp only [push,pull,le_max_iff,le_min_iff,min_le_iff,max_le_iff,
    ← sub_le_iff_le_add,le_scale ha,le_scale (inv_pos.mpr ha),inv_inv]
theorem pull_push {a : ℝ} (ha : 0<a) (h g y : ℝ) : pull a h g (push a h g y)=y :=
  le_antisymm ((le_push ha ..).mp le_rfl) ((push_le ha ..).mp le_rfl)
theorem push_pull {a : ℝ} (ha : 0<a) (h g v : ℝ) : push a h g (pull a h g v)=v :=
  le_antisymm ((push_le ha ..).mpr le_rfl) ((le_push ha ..).mpr le_rfl)

def F (a K : ℝ) (u : W) : W :=
  let g := tent K u.2.1 u.2.2.2
  (u.1,u.2.1,push a (height u.1 g) g u.2.2.1,u.2.2.2)
def G (a K : ℝ) (u : W) : W :=
  let g := tent K u.2.1 u.2.2.2
  (u.1,u.2.1,pull a (height u.1 g) g u.2.2.1,u.2.2.2)
theorem tentPL (K : ℝ) : PL (fun u => tent K u.2.1 u.2.2.2) :=
  (PL.c 0).hi (((PL.c 1).sub PL.x.abs).sub (PL.z.abs.scale K))
theorem heightPL (K : ℝ) : PL (fun u => height u.1 (tent K u.2.1 u.2.2.2)) :=
  ((PL.c 0).hi PL.time).lo (tentPL K)
theorem forwardPL (a K : ℝ) : PL (fun u => (F a K u).2.2.1) :=
  PL.y.hi ((PL.y.add (heightPL K)).lo (((PL.y.scale a).add (tentPL K)).lo
    ((PL.y.scale a⁻¹).add (tentPL K))))
theorem backwardPL (a K : ℝ) : PL (fun u => (G a K u).2.2.1) :=
  PL.y.lo ((PL.y.sub (heightPL K)).hi (((PL.y.sub (tentPL K)).scale a⁻¹).hi
    ((PL.y.sub (tentPL K)).scale a)))
def ambient (a K : ℝ) (ha : 0<a) : W ≃ₜ W where
  toFun := F a K
  invFun := G a K
  left_inv u := by rcases u with ⟨t,x,y,z⟩; simp [F,G,pull_push ha]
  right_inv u := by rcases u with ⟨t,x,y,z⟩; simp [F,G,push_pull ha]
  continuous_toFun := PL.time.cont.prodMk (PL.x.cont.prodMk ((forwardPL a K).cont.prodMk PL.z.cont))
  continuous_invFun := PL.time.cont.prodMk (PL.x.cont.prodMk ((backwardPL a K).cont.prodMk PL.z.cont))

theorem starts (a K : ℝ) (p : V) : F a K (0,p)=(0,p) := by
  rcases p with ⟨x,y,z⟩
  simp [F,height,tent,push, max_eq_left, min_eq_left]
theorem atZero (a K t x z : ℝ) : (F a K (t,x,0,z)).2.2.1 = height t (tent K x z) := by
  have hg : 0≤tent K x z := le_max_left ..
  have h₀ : 0≤height t (tent K x z) := le_min (le_max_left ..) hg
  have h₁ : height t (tent K x z) ≤ tent K x z := min_le_right ..
  simpa [F,push,min_eq_left h₁,max_eq_right h₀]
theorem sends (a K x : ℝ) (hx : |x|≤1) :
    F a K (1,x,0,0)=(1,x,1-|x|,0) := by
  have hg : 0≤1-|x| := by linarith
  have hh : 1-|x| ≤ 1 := by linarith [abs_nonneg x]
  have h := atZero a K 1 x 0
  simpa [F, height,tent, max_eq_right hg,min_eq_right hh] using h
end
end AmbientTriangle
