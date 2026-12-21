import ArrayInput

namespace HardPetal.MedJM.Display
open ReturnGrid


def parameters (l : Layout) (first : Bool) : Parameters :=
  if first then ⟨4,l.top,4,3,l.top,l.o,l.X,l.h,l.p,l.Y,l.g⟩
  else ⟨0,l.u,l.u,l.u+1,l.top,l.p,l.Y,l.g,l.p,l.Y,l.g⟩

def action : Move → Action
  | .plusLiftOne | .plusLiftTwo | .minusLiftOne | .minusLiftTwo => .raiseBar
  | .plusExtendOne | .plusExtendTwo | .minusExtendOne | .minusExtendTwo => .moveRight
  | .plusCollarOne | .plusCollarTwo | .minusCollarOne | .minusCollarTwo => .shift
  | .plusFloor | .minusFloor => .floor
  | .plusCeiling => .top

def select (s : Move) (k : ℤ) :=
  let l := layout k s.branch
  frame k (parameters l (s.cut l).first) (action s)

open Set AmbientTriangle

theorem box_eq (s : Move) (k : ℤ) :
    rectangle (select s k).disk=rectangle (s.cut (layout k s.branch)).disk := by
  ext x
  cases s <;>
    simp only [select,action,parameters,Move.cut,Move.branch,layout,frame,box,place,rectangle,
      coordBetween,ite_true,Bool.false_eq_true,ite_false,mem_ofPred_eq,or_comm]

noncomputable def printedTips (s : Move) (k : ℤ) :=
  let m := manuscriptChart.map
  let d := (select s k).tips
  ({m (point d.a),m (point d.b)} : Set Space)

theorem tips_eq (s : Move) (k : ℤ) :
    let d := (s.cut (layout k s.branch)).tips
    let m := manuscriptChart.map
    printedTips s k={m (point d.a),m (point d.b)} := by
  cases s <;> first | rfl | exact Set.pair_comm _ _

/-- Intersections in unscaled coordinates for each occurrence of
the five printed actions in the two schedules. -/
theorem rectangle_test {k : ℤ} (h : 1≤k) (s : Move) :
    let l := layout k s.branch
    let m := manuscriptChart.map
    (m '' rectangle (select s k).disk) ∩ (m '' remaining s l)=printedTips s k ∧
      ∃ H : RelMove (m '' remaining s l) (m '' strand s l true) (m '' strand s l false),
        PolyhedralMap H.H ∧ PolyhedralMap H.H.symm := by
  dsimp only
  rw [box_eq,tips_eq]
  exact manuscriptStep h s

end HardPetal.MedJM.Display
