import ReturnGrid
set_option linter.unusedSimpArgs false
namespace ReturnGrid
inductive Axes | xy | yx | xz | zx | yz | zy deriving DecidableEq
def Axes.order (a : Axes) (p : Pt) : Pt :=
  match a with
  | .xy => p
  | .yx => ⟨p.y,p.x,p.z⟩
  | .xz => ⟨p.x,p.z,p.y⟩
  | .zx => ⟨p.z,p.x,p.y⟩
  | .yz => ⟨p.y,p.z,p.x⟩
  | .zy => ⟨p.z,p.y,p.x⟩
inductive Shape | side | floor | cap deriving DecidableEq
structure Frame where
  sh : Shape
  ax : Axes
  p : Pt
  u : Pt
  v : Pt
def frame (s : Move) (l : Layout) : Frame :=
  match s with
  | .plusLiftTwo => ⟨.side,.yz,⟨l.p,l.u,1⟩,⟨l.p,0,1⟩,⟨l.p,l.u,l.g⟩⟩
  | .plusExtendTwo => ⟨.side,.yx,⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩,⟨l.Y,l.u,l.g⟩⟩
  | .plusCollarTwo => ⟨.side,.xy,⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩⟩
  | .plusLiftOne => ⟨.side,.yz,⟨l.o,l.top,1⟩,⟨l.o,4,1⟩,⟨l.o,l.top,l.h⟩⟩
  | .plusExtendOne => ⟨.side,.yx,⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩,⟨l.X,l.top,l.h⟩⟩
  | .plusCollarOne => ⟨.side,.xy,⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩,⟨l.X,3,l.h⟩⟩
  | .plusFloor => ⟨.floor,.xz,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.Y,0,0⟩⟩
  | .plusCeiling => ⟨.cap,.xz,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.last,l.top,l.h⟩⟩
  | .minusLiftOne => ⟨.side,.yz,⟨l.o,l.top,1⟩,⟨l.o,4,1⟩,⟨l.o,l.top,l.h⟩⟩
  | .minusExtendOne => ⟨.side,.yx,⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩,⟨l.X,l.top,l.h⟩⟩
  | .minusCollarOne => ⟨.side,.xy,⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩,⟨l.X,3,l.h⟩⟩
  | .minusLiftTwo => ⟨.side,.yz,⟨l.p,l.u,1⟩,⟨l.p,0,1⟩,⟨l.p,l.u,l.g⟩⟩
  | .minusExtendTwo => ⟨.side,.yx,⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩,⟨l.Y,l.u,l.g⟩⟩
  | .minusCollarTwo => ⟨.side,.xy,⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩⟩
  | .minusFloor => ⟨.floor,.xz,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.Y,0,0⟩⟩
def wall (s : Move) (l : Layout) (old : Bool) (q : Pt) : Prop :=
  let f := frame s l
  let v := f.ax.order q
  let o := dbl (f.ax.order f.p)
  let r := dbl (f.ax.order f.u)
  let t := dbl (f.ax.order f.v)
  inBox (s.cut l).disk q ∧ match f.sh,old with
    | .side,true => v.y=o.y
    | .side,false => v.x=o.x ∨ v.x=r.x ∨ v.y=t.y
    | .floor,true => v.x=r.x ∨ v.y=o.y
    | .floor,false => v.x=o.x ∨ v.y=t.y
    | .cap,false => v.x=o.x ∧ 2≤v.y
    | .cap,true => v.x=r.x ∨ v.y=o.y ∨ v.y=t.y ∨ (v.x=o.x ∧ v.y≤2)
def pathEdges (s : Move) (l : Layout) (old : Bool) := if old then (s.cut l).old else (s.cut l).fresh
def axisAligned (e : Edge) := (e.a.x=e.b.x ∧ e.a.y=e.b.y) ∨
  (e.a.x=e.b.x ∧ e.a.z=e.b.z) ∨ (e.a.y=e.b.y ∧ e.a.z=e.b.z)
theorem pathAligned (s : Move) (l : Layout) (old : Bool) (e : Edge) (h : e∈pathEdges s l old) : axisAligned e := by
  cases s <;> cases old <;> (as_aux_lemma =>
    simp [pathEdges,Move.cut,edges] at h
    repeat' rcases h with h|h
    all_goals simp [axisAligned])
theorem pathBoxWall {k : Int} (hk : 1≤k) (s : Move) (o : Bool) (q : Pt) :
    let l := layout k s.branch
    (∃ e∈pathEdges s l o,inBox e q) ↔ wall s l o q := by
  cases q with | mk x y z =>
  cases s <;> cases o <;> (as_aux_lemma =>
    simp [wall,frame,Axes.order,pathEdges,Move.cut,Move.branch,layout,Layout.X,Layout.Y,Layout.u,Layout.top,
      inBox,edges,bt,dbl]
    omega)
end ReturnGrid
