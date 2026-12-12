import Rectangles
import Frames
import SideChart
import FloorChart
import CapChart
namespace ReturnGrid
noncomputable section
open AmbientTriangle Set
theorem squareFrame (f : Frame)
    (h : (f.ax.order f.p).x≠(f.ax.order f.u).x ∧ (f.ax.order f.p).y≠(f.ax.order f.v).y) (p : Space) :
    square (f.unit p) ↔ frameBox f (encode p) := by
  rw [frameBox,orderEncode]
  let q := f.ax.shuffle p
  let a := f.ax.order f.p
  let bx := (f.ax.order f.u).x
  let cy := (f.ax.order f.v).y
  change (0≤unitCoord a.x bx q.1 ∧ unitCoord a.x bx q.1≤1 ∧ 0≤unitCoord a.y cy q.2.1 ∧
    unitCoord a.y cy q.2.1≤1 ∧ q.2.2-(a.z:ℝ)=0) ↔
    bt (2*a.x) (2*bx) (code q.1) ∧ bt (2*a.y) (2*cy) (code q.2.1) ∧ code q.2.2=2*a.z
  rw [←unit_range h.1,←unit_range h.2,exactPoint,sub_eq_zero]
  tauto
theorem capLow (v : ℝ) : unitCoord (0:ℤ) (3:ℤ) v≤1/3 ↔ code v≤2 := by
  have h := rightCode 1 v
  norm_num [unitCoord] at h ⊢
  constructor <;> intro a
  · apply h.mpr; linarith
  · have := h.mp a; linarith
theorem capHigh (v : ℝ) : 1/3≤unitCoord (0:ℤ) (3:ℤ) v ↔ 2≤code v := by
  have h := leftCode 1 v
  norm_num [unitCoord] at h ⊢
  constructor <;> intro a
  · apply h.mpr; linarith
  · have := h.mp a; linarith
def realMask (sh : Shape) (old : Bool) (p : Space) : Prop := match sh,old with
    | .side,true => p.2.1=0
    | .side,false => p.1=0 ∨ p.1=1 ∨ p.2.1=1
    | .floor,true => p.1=1 ∨ p.2.1=0
    | .floor,false => p.1=0 ∨ p.2.1=1
    | .cap,false => p.1=0 ∧ 1/3≤p.2.1
    | .cap,true => p.1=1 ∨ p.2.1=0 ∨ p.2.1=1 ∨ (p.1=0 ∧ p.2.1≤1/3)
def cellMask (f : Frame) (old : Bool) (q : Pt) : Prop :=
  let v := f.ax.order q
  let o := dbl (f.ax.order f.p)
  let r := dbl (f.ax.order f.u)
  let t := dbl (f.ax.order f.v)
  match f.sh,old with
    | .side,true => v.y=o.y
    | .side,false => v.x=o.x ∨ v.x=r.x ∨ v.y=t.y
    | .floor,true => v.x=r.x ∨ v.y=o.y
    | .floor,false => v.x=o.x ∨ v.y=t.y
    | .cap,false => v.x=o.x ∧ 2≤v.y
    | .cap,true => v.x=r.x ∨ v.y=o.y ∨ v.y=t.y ∨ (v.x=o.x ∧ v.y≤2)
theorem maskBridge (f : Frame) (p : Space) (o : Bool)
    (h : (f.ax.order f.p).x≠(f.ax.order f.u).x ∧ (f.ax.order f.p).y≠(f.ax.order f.v).y)
    (hc : f.sh=.cap → (f.ax.order f.p).y=0 ∧ (f.ax.order f.v).y=3) :
    realMask f.sh o (f.unit p) ↔ cellMask f o (encode p) := by
  cases sh : f.sh <;> cases o
  all_goals simp only [realMask,cellMask,sh,Frame.unit,norm3,orderEncode,dbl,
    unit_zero h.1,unit_one h.1,unit_zero h.2,unit_one h.2]
  all_goals try rfl
  all_goals obtain ⟨ha,hb⟩ := hc sh
  all_goals simp only [ha,hb,capLow,capHigh]; rfl

theorem normalizedFace {k : Int} (hk : 1≤k) (s : Move) (o : Bool) (p : Space) :
    let l := layout k s.branch
    let f := frame s l
    face f.sh o (f.unit p) ↔ p∈strand s l o := by
  let l := layout k s.branch
  let f := frame s l
  have sw := strandWall hk s o p
  have hd := frameBox_eq hk s (encode p)
  dsimp only at sw hd ⊢
  rw [sw]
  exact and_congr ((squareFrame f (sideLengths hk s) p).trans hd.symm)
    (maskBridge f p o (sideLengths hk s) (capCoordinates s))

def Shape.template : Shape→Chart | .side => Side.chart | .floor => Floor.chart | .cap => Cap.chart
theorem templateDisk (sh : Shape) (p : Space) : sh.template.map.symm p∈triangle ↔ square p := by
  rcases p with ⟨u,v,z⟩
  cases sh
  · change (|Side.back0 u v|≤1 ∧ z=0 ∧ 0≤Side.back1 u v ∧ Side.back1 u v≤1-|Side.back0 u v|) ↔ _
    have H := Side.diskSpec u v; dsimp [square]; tauto
  · change (|Floor.back0 u v|≤1 ∧ z=0 ∧ 0≤Floor.back1 u v ∧ Floor.back1 u v≤1-|Floor.back0 u v|) ↔ _
    have H := Floor.diskSpec u v; dsimp [square]; tauto
  · change (|Cap.back0 u v|≤1 ∧ z=0 ∧ 0≤Cap.back1 u v ∧ Cap.back1 u v≤1-|Cap.back0 u v|) ↔ _
    have H := Cap.diskSpec u v; dsimp [square]; tauto
def Shape.forwardOld : Shape→Bool | .cap=>false | _=>true
theorem templateBase (sh : Shape) (p : Space) :
    sh.template.map.symm p∈baseArc ↔ face sh sh.forwardOld p := by
  rcases p with ⟨u,v,z⟩; cases sh
  · change (|Side.back0 u v|≤1 ∧ Side.back1 u v=0 ∧ z=0) ↔ _
    have H := Side.baseSpec u v
    simp only [face,square,Shape.forwardOld]
    grind
  · change (|Floor.back0 u v|≤1 ∧ Floor.back1 u v=0 ∧ z=0) ↔ _
    have H := Floor.baseSpec u v
    simp only [face,square,Shape.forwardOld]
    grind
  · change (|Cap.back0 u v|≤1 ∧ Cap.back1 u v=0 ∧ z=0) ↔ _
    have H := Cap.baseSpec u v
    simp only [face,square,Shape.forwardOld]
    grind
theorem templateRoof (sh : Shape) (p : Space) :
    sh.template.map.symm p∈roofArc ↔ face sh (!sh.forwardOld) p := by
  rcases p with ⟨u,v,z⟩; cases sh
  · change (|Side.back0 u v|≤1 ∧ Side.back1 u v=1-|Side.back0 u v| ∧ z=0) ↔ _
    have H := Side.roofSpec u v
    simp only [face,square,Shape.forwardOld,Bool.not_true,Bool.not_false]
    grind
  · change (|Floor.back0 u v|≤1 ∧ Floor.back1 u v=1-|Floor.back0 u v| ∧ z=0) ↔ _
    have H := Floor.roofSpec u v
    simp only [face,square,Shape.forwardOld,Bool.not_true,Bool.not_false]
    grind
  · change (|Cap.back0 u v|≤1 ∧ Cap.back1 u v=1-|Cap.back0 u v| ∧ z=0) ↔ _
    have H := Cap.roofSpec u v
    simp only [face,square,Shape.forwardOld,Bool.not_true,Bool.not_false]
    grind
end
end ReturnGrid
