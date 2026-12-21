import ArrayInput

namespace HardPetal.MedJM.Display
open ReturnGrid


open PetalProjection

def ends (b : Branch) (l : Layout) (i : Tag) :=
  let e := edge b l i
  (xy e.a,xy e.b)

theorem directions (b : Branch) (l : Layout) (j : ℤ) :
    [Tag.av j,Tag.ah j,Tag.bh j,Tag.bv j].map (ends b l)=ascending l.n j := rfl

theorem ranges (b : Branch) (l : Layout) (j : ℤ) :
    (valid b l (.av j) ↔ 0≤j ∧ j<l.n) ∧
    (valid b l (.ah j) ↔ 0≤j ∧ j<l.n-1) ∧
    (valid b l (.bh j) ↔ 0≤j ∧ j<l.n) ∧
    (valid b l (.bv j) ↔ 0≤j ∧ j<l.n-1) := by simp [valid];omega

def printedRow (b : Branch) (aOver : Bool) (k m : ℤ) :=
  let r := gridRows k m
  let p := if aOver then r.1 else r.2
  if b=.plus then p.1 else p.2

def occurs (b : Branch) (f : Bool) (k r : ℤ) :=
  ∃ m, 0≤m ∧ m<(printedRow b f k m).2 ∧ r=(printedRow b f k m).1

theorem crossing_rows {k : ℤ} (h : 1≤k) (b : Branch) (s : ℤ) :
    (actual k b (.av s,.bh s) ↔ occurs b true k (2*s+1)) ∧
    (actual k b (.bv s,.ah s) ↔ occurs b false k (2*s+2)) := by
  have t := Rounded.positions h b s
  cases b <;> exact t

theorem overpasses (b : Branch) (l : Layout) (s : ℤ) :
    firstOver (.av s) (.bh s) b l=true ∧ firstOver (.bv s) (.ah s) b l=false :=
  ⟨rfl,rfl⟩

end HardPetal.MedJM.Display
