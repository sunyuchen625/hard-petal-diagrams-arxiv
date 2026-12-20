import LiftEliminate
import Mathlib.Tactic.FieldSimp

namespace HardPetal.Vertical
noncomputable section

/-- A position on the planar graph and the heights of its two lifts. -/
structure Mark where
  x : ℝ
  y : ℝ
  z : ℝ
  h : ℝ

structure Strip where
  a : Mark
  b : Mark

def blend (r a b : ℝ) := (1-r)*a+r*b

def atPos (e : Strip) (r : ℝ) : Mark :=
  ⟨blend r e.a.x e.b.x,blend r e.a.y e.b.y,blend r e.a.z e.b.z,blend r e.a.h e.b.h⟩

def On (e : Strip) (p : Mark) := ∃ r : ℝ, 0≤r ∧ r≤1 ∧ p=atPos e r

def Order (p q : Mark) : Prop :=
  p.x=q.x → p.y=q.y → (p.z≤q.z → p.h≤q.h) ∧ (p.z<q.z → p.h<q.h)

def Compatible (e f : Strip) := ∀ p q, On e p → On f q → Order p q

def col (a b c d e : ℝ) : Form where
  toFun w := w 0*a+w 1*b-w 2*c-w 3*d+w 4*e
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' r u := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem col_eval (a b c d e : ℝ) (w : Weights) :
    col a b c d e w=w 0*a+w 1*b-w 2*c-w 3*d+w 4*e := rfl

def X (e f : Strip) := col e.a.x e.b.x f.a.x f.b.x 0
def Y (e f : Strip) := col e.a.y e.b.y f.a.y f.b.y 0
def Z (e f : Strip) := col e.a.z e.b.z f.a.z f.b.z 1
def D := col 1 1 1 1 0
def B (e f : Strip) := col (-e.a.h) (-e.b.h) (-f.a.h) (-f.b.h) 0

theorem norm_blend {w u R : ℝ} (r : 0<R) (s : w+u=R) (a b : ℝ) :
    R * blend (u/R) a b = w*a+u*b := by
  unfold blend
  have rw : w=R-u := by linarith
  rw [rw]
  field_simp

/-- A violated combination gives two points over the same base whose
vertical order has changed. The two sums of weights agree because the
constant coefficient is zero. -/
theorem no_conflict {e f : Strip} (h : Compatible e f)
    (w : Weights) (pos : Positive w)
    (hx : X e f w=0) (hy : Y e f w=0) (hz : Z e f w=0) (hd : D w=0) :
    Good w (B e f w) := by
  simp only [X,Y,Z,D,col_eval,mul_zero,mul_one,add_zero] at hx hy hz hd
  have h0 := pos 0
  have h1 := pos 1
  have h2 := pos 2
  have h3 := pos 3
  have h4 := pos 4
  let R := w 0 + w 1
  have k : w 2+w 3=R := by dsimp [R]; linarith
  rcases (add_nonneg h0 h1).eq_or_lt with zero|r
  · have a : w 0=0 := by linarith
    have b : w 1=0 := by linarith
    have c : w 2=0 := by linarith
    have d : w 3=0 := by linarith
    simp [a,b,c,d] at hz
    simp [Good,B,col_eval,a,b,c,d,hz]
  · have l := norm_blend (w:=w 0) (u:=w 1) r rfl
    have m := norm_blend r k
    have hl : On e (atPos e (w 1/R)) :=
      ⟨_,div_nonneg h1 r.le,(div_le_one r).mpr (by linarith),rfl⟩
    have hm : On f (atPos f (w 3/R)) :=
      ⟨_,div_nonneg h3 r.le,(div_le_one r).mpr (by dsimp [R] at k; linarith),rfl⟩
    have xy (a b c d : ℝ) (g : w 0*a+w 1*b-w 2*c-w 3*d=0) :
        blend (w 1/R) a b=blend (w 3/R) c d :=
      mul_left_cancel₀ r.ne' (by rw [l,m]; linarith)
    have v := h _ _ hl hm (xy _ _ _ _ hx) (xy _ _ _ _ hy)
    have st : R*blend (w 1/R) e.a.z e.b.z + w 4 = R*blend (w 3/R) f.a.z f.b.z := by
      rw [l,m]; linarith
    have eq : B e f w = R*blend (w 3/R) f.a.h f.b.h - R*blend (w 1/R) e.a.h e.b.h := by
      rw [l,m,B,col_eval]; ring
    rw [eq]
    dsimp only [atPos] at v
    have rr : 0<R := r
    constructor
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (v.1 ((mul_le_mul_iff_right₀ rr).mp (by rw [←st]; exact le_add_of_nonneg_right h4))) r.le)
    · intro ha
      exact sub_pos.mpr (mul_lt_mul_of_pos_left
        (v.2 ((mul_lt_mul_iff_right₀ rr).mp (by rw [←st]; exact lt_add_of_pos_right _ ha))) r)

end
end HardPetal.Vertical
