import ChartMove
import Boundary
import ReturnReal
namespace ReturnGrid
noncomputable section
open AmbientTriangle
def spatialChart (f g : Space→Space) (hi : Function.LeftInverse g f) (hj : Function.RightInverse g f)
    (hf : PLMap (fun w=>(w.1,f w.2))) (hg : PLMap (fun w=>(w.1,g w.2))) : Chart where
  map :=
    { toFun := f, invFun := g, left_inv := hi, right_inv := hj
      continuous_toFun := (hf.x.cont.comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)).prodMk
        ((hf.y.cont.comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)).prodMk
          (hf.z.cont.comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)))
      continuous_invFun := (hg.x.cont.comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)).prodMk
        ((hg.y.cont.comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)).prodMk
          (hg.z.cont.comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id))) }
  forward := hf
  backward := hg
def Axes.shuffle (a : Axes) (p : Space) : Space :=
  match a with
  | .xy => p
  | .yx => (p.2.1,p.1,p.2.2)
  | .xz => (p.1,p.2.2,p.2.1)
  | .zx => (p.2.2,p.1,p.2.1)
  | .yz => (p.2.1,p.2.2,p.1)
  | .zy => (p.2.2,p.2.1,p.1)
def Axes.inv : Axes→Axes | .zx => .yz | .yz=>.zx | a=>a
theorem shufflePL (a : Axes) : PLMap (fun w=>(w.1,a.shuffle w.2)) := by
  cases a <;> constructor <;> first | exact PL.time | exact PL.x | exact PL.y | exact PL.z
def Axes.chart (a : Axes) : Chart := spatialChart a.shuffle a.inv.shuffle
  (by intro p; cases a <;> rfl) (by intro p; cases a <;> rfl) (shufflePL _) (shufflePL _)
theorem orderEncode (a : Axes) (p : Space) : a.order (encode p) = encode (a.shuffle p) := by cases a <;> rfl

def unitCoord (a b x : ℝ) := (b-a)⁻¹*(x-a)
def fromUnit (a b x : ℝ) := a+(b-a)*x
theorem coordInv {a b : ℝ} (h:a≠b) (x : ℝ) : fromUnit a b (unitCoord a b x)=x := by
  simp [fromUnit,unitCoord,←mul_assoc,sub_ne_zero.mpr h.symm]
theorem invCoord {a b : ℝ} (h:a≠b) (x : ℝ) : unitCoord a b (fromUnit a b x)=x := by
  simp [fromUnit,unitCoord,←mul_assoc,sub_ne_zero.mpr h.symm]
def norm3 (a : Pt) (bx cy : ℤ) (p : Space) : Space :=
  (unitCoord a.x bx p.1, unitCoord a.y cy p.2.1,p.2.2-a.z)
def denorm3 (a : Pt) (bx cy : ℤ) (p : Space) : Space :=
  (fromUnit a.x bx p.1, fromUnit a.y cy p.2.1,p.2.2+a.z)
def boxChart (a : Pt) (bx cy : ℤ) (hx : a.x≠bx) (hy : a.y≠cy) : Chart :=
  spatialChart (norm3 a bx cy) (denorm3 a bx cy)
    (by intro p; simp [norm3,denorm3,coordInv (a:= (a.x:ℝ)) (by exact_mod_cast hx : (a.x:ℝ)≠bx),
      coordInv (a:= (a.y:ℝ)) (by exact_mod_cast hy : (a.y:ℝ)≠cy)])
    (by intro p; simp [norm3,denorm3,invCoord (a:= (a.x:ℝ)) (by exact_mod_cast hx : (a.x:ℝ)≠bx),
      invCoord (a:= (a.y:ℝ)) (by exact_mod_cast hy : (a.y:ℝ)≠cy)])
    ⟨PL.time,(PL.x.sub (PL.c _)).scale _,(PL.y.sub (PL.c _)).scale _,PL.z.sub (PL.c _)⟩
    ⟨PL.time,(PL.c _).add (PL.x.scale _),(PL.c _).add (PL.y.scale _),PL.z.add (PL.c _)⟩
def Frame.unit (f : Frame) (q : Space) := norm3 (f.ax.order f.p) (f.ax.order f.u).x (f.ax.order f.v).y (f.ax.shuffle q)
def Frame.chart (f : Frame) (h : (f.ax.order f.p).x≠(f.ax.order f.u).x ∧ (f.ax.order f.p).y≠(f.ax.order f.v).y) : Chart :=
  f.ax.chart.then (boxChart _ _ _ h.1 h.2)
theorem applyFrame (f : Frame) (h) (p : Space) : (f.chart h).map p=f.unit p := rfl

theorem unit_zero {a b : ℤ} (h : a≠b) (x : ℝ) : unitCoord a b x=0 ↔ code x=2*a := by
  have h' : (b:ℝ)-a≠0 := sub_ne_zero.mpr (by exact_mod_cast h.symm)
  simp [unitCoord,h',exactPoint,sub_eq_zero]
theorem unit_one {a b : ℤ} (h : a≠b) (x : ℝ) : unitCoord a b x=1 ↔ code x=2*b := by
  have h' : (a:ℝ)≠b := by exact_mod_cast h
  rw [exactPoint]
  constructor
  · intro e; have hh := coordInv h' x; rw [e] at hh; simpa [fromUnit] using hh.symm
  · rintro rfl; simp [unitCoord,sub_ne_zero.mpr h'.symm]
theorem unit_range {a b : ℤ} (h : a≠b) (x : ℝ) :
    (0≤unitCoord a b x ∧ unitCoord a b x≤1) ↔ bt (2*a) (2*b) (code x) := by
  rw [bt,leftCode,rightCode,leftCode,rightCode]
  have hh : (a:ℝ)≠b := by exact_mod_cast h
  rcases lt_or_gt_of_ne hh with e|e
  · simp [unitCoord,←div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr e),div_le_iff₀ (sub_pos.mpr e)]
    grind
  · simp [unitCoord,←div_eq_inv_mul,le_div_iff_of_neg (sub_neg.mpr e),div_le_iff_of_neg (sub_neg.mpr e)]
    grind
def square (p : Space) := 0≤p.1 ∧ p.1≤1 ∧ 0≤p.2.1 ∧ p.2.1≤1 ∧ p.2.2=0
def face (sh : Shape) (old : Bool) (p : Space) : Prop :=
  square p ∧ match sh,old with
    | .side,true => p.2.1=0
    | .side,false => p.1=0 ∨ p.1=1 ∨ p.2.1=1
    | .floor,true => p.1=1 ∨ p.2.1=0
    | .floor,false => p.1=0 ∨ p.2.1=1
    | .cap,false => p.1=0 ∧ 1/3≤p.2.1
    | .cap,true => p.1=1 ∨ p.2.1=0 ∨ p.2.1=1 ∨ (p.1=0 ∧ p.2.1≤1/3)
end
end ReturnGrid
