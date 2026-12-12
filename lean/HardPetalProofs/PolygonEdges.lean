
import ReturnGrid
namespace PetalProjection
open ReturnGrid

inductive Tag where
  | av (j : Int)
  | ah (j : Int)
  | topOld
  | topArm
  | outerOne
  | toeOne
  | lowerArm
  | neckOne
  | bh (j : Int)
  | bv (j : Int)
  | neckTwo
  | upperArm
  | toeTwo
  | outerTwo
  | floorRight
  | floorLeft
  deriving Repr, DecidableEq
abbrev XY := Int × Int
def xy (p : Pt) : XY := (p.x,p.y)
def valid (b : Branch) (l : Layout) : Tag → Prop
  | .av j => 0≤j ∧ j<l.n
  | .ah j => 0≤j ∧ j+1<l.n
  | .topOld => b=.minus
  | .topArm => True
  | .outerOne => True
  | .toeOne => True
  | .lowerArm => True
  | .neckOne => True
  | .bh j => 0≤j ∧ j<l.n
  | .bv j => 0≤j ∧ j+1<l.n
  | .neckTwo => True
  | .upperArm => True
  | .toeTwo => True
  | .outerTwo => True
  | .floorRight => True
  | .floorLeft => True
def edge (b : Branch) (l : Layout) : Tag → Edge
  | .av j => ⟨⟨col l.n j,8*j,1⟩,⟨col l.n j,8*j+8,1⟩⟩
  | .ah j => ⟨⟨col l.n j,8*j+8,0⟩,⟨col l.n (j+1),8*j+8,0⟩⟩
  | .topOld => ⟨⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩⟩
  | .topArm => ⟨⟨if b=.plus then l.last else l.o,l.top,l.h⟩,⟨l.X,l.top,l.h⟩⟩
  | .outerOne => ⟨⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩⟩
  | .toeOne => ⟨⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩⟩
  | .lowerArm => ⟨⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩⟩
  | .neckOne => ⟨⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩⟩
  | .bh j => ⟨⟨col l.n (l.n+j),8*j+4,0⟩,⟨col l.n (l.n+j+1),8*j+4,0⟩⟩
  | .bv j => ⟨⟨col l.n (l.n+j+1),8*j+4,1⟩,⟨col l.n (l.n+j+1),8*j+12,1⟩⟩
  | .neckTwo => ⟨⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩⟩
  | .upperArm => ⟨⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩⟩
  | .toeTwo => ⟨⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩⟩
  | .outerTwo => ⟨⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩⟩
  | .floorRight => ⟨⟨l.Y,0,0⟩,⟨l.p,0,0⟩⟩
  | .floorLeft => ⟨⟨l.p,0,0⟩,⟨0,0,0⟩⟩
def prev (b : Branch) (l : Layout) : Tag → Tag
  | .av j => if j=0 then .floorLeft else .ah (j-1)
  | .ah j => .av j
  | .topOld => .av (l.n-1)
  | .topArm => if b=.plus then .av (l.n-1) else .topOld
  | .outerOne => .topArm
  | .toeOne => .outerOne
  | .lowerArm => .toeOne
  | .neckOne => .lowerArm
  | .bh j => if j=0 then .neckOne else .bv (j-1)
  | .bv j => .bh j
  | .neckTwo => .bh (l.n-1)
  | .upperArm => .neckTwo
  | .toeTwo => .upperArm
  | .outerTwo => .toeTwo
  | .floorRight => .outerTwo
  | .floorLeft => .floorRight
def next (b : Branch) (l : Layout) : Tag → Tag
  | .av j => if j+1<l.n then .ah j else if b=.plus then .topArm else .topOld
  | .ah j => .av (j+1)
  | .topOld => .topArm
  | .topArm => .outerOne
  | .outerOne => .toeOne
  | .toeOne => .lowerArm
  | .lowerArm => .neckOne
  | .neckOne => .bh 0
  | .bh j => if j+1<l.n then .bv j else .neckTwo
  | .bv j => .bh (j+1)
  | .neckTwo => .upperArm
  | .upperArm => .toeTwo
  | .toeTwo => .outerTwo
  | .outerTwo => .floorRight
  | .floorRight => .floorLeft
  | .floorLeft => .av 0
def spacer (b : Branch) (l : Layout) (i : Tag) : Edge :=
  ⟨(edge b l (prev b l i)).b,(edge b l i).a⟩
def strictBt (a b x : Int) := (a<x ∧ x<b) ∨ (b<x ∧ x<a)
def openEdge (e : Edge) (c : XY) :=
  (e.a.x=e.b.x ∧ c.1=e.a.x ∧ strictBt e.a.y e.b.y c.2) ∨
  (e.a.y=e.b.y ∧ c.2=e.a.y ∧ strictBt e.a.x e.b.x c.1)
def crosses (v h : Edge) :=
  v.a.x=v.b.x ∧ h.a.y=h.b.y ∧ strictBt h.a.x h.b.x v.a.x ∧ strictBt v.a.y v.b.y h.a.y
/-- Sign of det(over,under) for oriented vertical and horizontal strands. -/
def crossSign (v h : Edge) : Int :=
  let same := (v.a.y<v.b.y ↔ h.a.x<h.b.x)
  if v.a.z>h.a.z then (if same then -1 else 1) else (if same then 1 else -1)
def listed (b : Branch) (l : Layout) : Tag → Tag → Prop
  | .av j,.bh s => j=s ∧ s%2=1
  | .bv j,.ah s => j=s ∧ s%2=(if b=.plus then 1 else 0)
  | .av j,.upperArm => b=.plus ∧ j=l.n-1
  | .outerOne,.upperArm => True
  | _,_ => False

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
local macro "coords" : tactic => `(tactic|
  (simp [edge,prev,next,valid,xy,strictBt,openEdge,crosses,listed,crossSign,layout,Layout.u,Layout.top,Layout.X,Layout.Y,col] at *
   repeat' first | (solve | omega) | (split at * <;> simp_all (config := {failIfUnchanged := false}) only [Tag.av.injEq,Tag.bv.injEq,Tag.ah.injEq,Tag.bh.injEq, Prod.mk.injEq,reduceCtorEq,and_true,true_and,and_false,false_and])
   all_goals omega))

theorem axial {k : Int} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i) :
    let e := edge b (layout k b) i
    e.a.z=e.b.z ∧ ((e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x)) := by
  cases i <;> cases b <;> (as_aux_lemma => coords)

end PetalProjection
