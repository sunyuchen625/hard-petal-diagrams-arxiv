import RibbonRealization

/-! Vertex weights descend through the seams. A continuous change
of coordinate in a triangle chart cannot manufacture a second
crossing in the middle of a core edge. -/
namespace HardPetal.Surface
open PetalProjection PetalProjection.Ribbon ReturnGrid
noncomputable section
variable {m : ℕ}

def weight (t : Dart m → Dart m) (a : Node m → ℝ) (x : Tiles m) :=
  let v := tri t x.1.1 x.1.2
  let p := x.2.val
  (1-p.1-p.2)*a v.1 + p.1*a v.2.1 + p.2*a v.2.2

theorem onSide (t : Dart m → Dart m) (a : Node m → ℝ) (s : Slot m) (r : UnitSeg) :
    weight t a (point s r) = (1-r.val)*a (arc t s).1 + r.val*a (arc t s).2 := by
  obtain ⟨i,j,k⟩ := s
  cases k <;> simp [weight,point,side,arc]; ring

variable {S : Type*} [TopologicalSpace S] {v o : Fin m → Bool}
theorem invariant (u : Atlas (vertexTurn v o) S) (a : Node m → ℝ) {x y : Tiles m}
    (h : u.draw x=u.draw y) :
    weight (vertexTurn v o) a x=weight (vertexTurn v o) a y := by
  rw [u.fibre] at h
  induction h with
  | rel x y e =>
    obtain ⟨s,r,rfl,rfl⟩ := e
    rw [onSide,onSide,oriented v o s]
    simp [reverse,add_comm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

def value (a : Node m → ℝ) (d : Dart m) (i : Bool) (r : UnitSeg) : ℝ :=
  if i then (1-r.val)*a (M d)+r.val*a (mid d)
  else (1-r.val)*a (.crossing d.label)+r.val*a (M d)

theorem onRay (t : Dart m → Dart m) (a : Node m → ℝ) (d : Dart m) (i : Bool) (r : UnitSeg) :
    weight t a (ray d i r) = value a d i r := by
  cases i <;> simp [ray,onSide,arc,tri,value]

theorem read (u : Atlas (vertexTurn v o) S) {d e : Dart m} {i j : Bool} {r s : UnitSeg}
    (h : u.draw (ray d i r)=u.draw (ray e j s)) (a : Node m → ℝ) :
    value a d i r=value a e j s := by
  rw [←onRay (vertexTurn v o),←onRay (vertexTurn v o)]
  exact invariant u a h

def gate : Node m → ℝ
  | .crossing _ => 0
  | .port _ _ => 1
  | .middle _ _ => 2
  | .center _ => 3

theorem gateAt (d : Dart m) (i : Bool) (r : UnitSeg) :
    value gate d i r = (if i then 1 else 0)+r.val := by
  cases i <;> simp [value,gate,M,mid]; ring

open Classical in
def marker (n x : Node m) : ℝ := if x=n then 1 else 0

theorem equalNode {x y : Node m} (e : ∀ a : Node m → ℝ, a x=a y) : x=y := by
  classical
  by_contra h
  have k := e (marker y)
  simp [marker,h] at k

end
end HardPetal.Surface
