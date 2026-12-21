import WarpLemma

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

abbrev flat (a b y : ℝ) := arc (a,y,0) (b,y,0)
abbrev pin (x y h : ℝ) := arc (x,y,0) (x,y,h)
def top (x a b h : ℝ) := pin x a h ∪ rail x h a b ∪ pin x b h
abbrev cap (x a b : ℝ) := top x a b 1

def span (a b x : ℝ) := min a b ≤ x ∧ x ≤ max a b
def crown (a b h y z : ℝ) :=
  0≤z ∧ z≤h ∧ span a b y ∧ (y=a ∨ y=b ∨ z=h)

variable {a b c d t u v w x y z h k : ℝ}

theorem between (l : 0≤t) (r : t≤1) (a b : ℝ) : span a b (blend t a b) := by
  unfold span
  rcases le_total a b with p|p
  · simp only [min_eq_left p,max_eq_right p]
    exact ⟨lo p l,hi p r⟩
  · rw [min_eq_right p,max_eq_left p]
    unfold blend
    constructor <;> nlinarith

theorem flat_at (e : (x,y,z)∈flat a b c) : y=c ∧ z=0 ∧ span a b x := by
  obtain ⟨t,l,r,g⟩ := interp.mp e
  simp only [stay,Prod.mk.injEq] at g
  obtain ⟨rfl,rfl,rfl⟩ := g
  exact ⟨rfl,rfl,between l r _ _⟩

theorem top_at (p : 0≤h) (e : (x,y,z)∈top w a b h) : x=w ∧ crown a b h y z := by
  rcases e with ((e|e)|e) <;>
    obtain ⟨t,l,r,g⟩ := interp.mp e <;> simp only [stay,Prod.mk.injEq] at g <;>
    obtain ⟨rfl,rfl,rfl⟩ := g
  · exact ⟨rfl,lo p l,hi p r,⟨min_le_left ..,le_max_left ..⟩,.inl rfl⟩
  · exact ⟨rfl,p,le_rfl,between l r _ _,.inr (.inr rfl)⟩
  · exact ⟨rfl,lo p l,hi p r,⟨min_le_right ..,le_max_right ..⟩,.inr (.inl rfl)⟩

theorem poly_top (x a b h : ℝ) : Poly (top x a b h) :=
  .join (.join (.line ..) (.line ..)) (.line ..)

theorem flat_symm (x a b : ℝ) : flat a b x = flat b a x := segment_symm ..

theorem top_symm (x a b h : ℝ) : top x a b h=top x b a h := by
  unfold top
  rw [turn x h a b]
  ac_rfl

theorem order_blend (k : 0≤t) (m : t≤1) (l : a<b) (r : c<d) :
    blend t a c < blend t b d := by
  unfold blend
  rcases k.eq_or_lt with e|p
  · rw [←e];simpa
  nlinarith [mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr l.le),
    mul_pos p (sub_pos.mpr r)]

theorem order_line (l : a<b ↔ c<d) (r : b<a ↔ d<c) :
    (blend t a b≤blend u a b → blend t c d≤blend u c d) ∧
    (blend t a b<blend u a b → blend t c d<blend u c d) := by
  have swap (z w t : ℝ) : blend t z w=blend (1-t) w z := by unfold blend; ring
  rcases lt_trichotomy a b with e|e|e
  · rcases lt_trichotomy t u with f|f|f
    · exact ⟨fun _ => (dif (l.mp e) f).le,fun _ => dif (l.mp e) f⟩
    · subst u;simp
    · simp [not_le.mpr (dif e f),not_lt.mpr (dif e f).le]
  · have g : c=d := by grind
    rw [e,g];simp
  · rw [swap a b t,swap a b u,swap c d t,swap c d u]
    rcases lt_trichotomy (1-t) (1-u) with f|f|f
    · exact ⟨fun _ => (dif (r.mp e) f).le,fun _ => dif (r.mp e) f⟩
    · rw [f];simp
    · simp [not_le.mpr (dif e f),not_lt.mpr (dif e f).le]

end
end HardPetal.Board
