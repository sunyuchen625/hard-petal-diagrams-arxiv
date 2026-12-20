import RibbonContacts
import SignedAmbient

namespace HardPetal.Surface
open PetalProjection PetalProjection.Ribbon ReturnGrid AmbientTriangle
noncomputable section

variable {m : ℕ}

def arg (r : ℝ) : W := (0,r,0,0)

def Polygonal (f : UnitSeg → ℝ) :=
  ∃ l : List Piece, (∀ r : UnitSeg, ∃ p∈l, p.contains (arg r.val)) ∧
    ∀ p∈l, ∀ r : UnitSeg, p.contains (arg r.val) → p.affine.val (arg r.val)=f r

/-- A polygonal height on the knot, specified independently in
each drawing. Only the two visits over a crossing are ordered. -/
structure Heights (o : Fin m → Bool) where
  onRay : Dart m → Bool → UnitSeg → ℝ
  atCross : Fin m → Bool → ℝ
  atMiddle : Dart m → ℝ
  poly : ∀ d i, Polygonal (onRay d i)
  junction : ∀ d, onRay d false stop=onRay d true start
  crossing : ∀ d, onRay d false start=atCross d.label d.firstPass
  middle : ∀ d, onRay d true stop=atMiddle (sourceDart d)
  over : ∀ u, atCross u (!(o u)) < atCross u (o u)

def consistent (a b x y : ℝ) := (a≤b → x≤y) ∧ (a<b → x<y)

theorem tie {a b x y} (p : a=b) (q : x=y) : consistent a b x y := by
  subst a x
  simp [consistent]

variable {o : Fin m → Bool}

theorem crossing_order (x y : Heights o) (l : Fin m) (a b : Bool) :
    consistent (x.atCross l a) (x.atCross l b) (y.atCross l a) (y.atCross l b) := by
  have h := x.over l
  have g := y.over l
  cases a <;> cases b <;> cases e : o l <;>
    simp only [consistent,e,Bool.not_true,Bool.not_false] at * <;> grind

theorem read_order {d e : Dart m} {i j : Bool} {r s : UnitSeg}
    (x y : Heights o) (h : Touch d i r e j s) :
    consistent (x.onRay d i r) (x.onRay e j s) (y.onRay d i r) (y.onRay e j s) := by
  cases h with
  | same => exact tie rfl rfl
  | crossing a =>
    rw [x.crossing,x.crossing,y.crossing,y.crossing,a]
    exact crossing_order _ _ _ _ _
  | middle a =>
    rw [x.middle,x.middle,y.middle,y.middle,a]
    exact tie rfl rfl
  | port => exact tie (x.junction _) (y.junction _)
  | back => exact tie (x.junction _).symm (y.junction _).symm

def braidOver (k : ℕ) (b : Branch) (i : Fin (2*k+1)) :=
  tileOver b (laneAfter i.val true)

theorem sameOver (k : ℕ) (hk : 1≤k) (b : Branch) : polygonOver k b=braidOver k b :=
  funext fun r => (sameReading k hk b r).1

theorem sameOrder {k : ℕ} (hk : 1≤k) {b : Branch} {d e : Dart (2*k+1)} {i j : Bool}
    {r s : UnitSeg} (x : Heights (polygonOver k b)) (y : Heights (braidOver k b))
    (h : Touch d i r e j s) :
    consistent (x.onRay d i r) (x.onRay e j s) (y.onRay d i r) (y.onRay e j s) := by
  have aux (a a' : Fin (2*k+1) → Bool) (e₀ : a=a') (f : Heights a) (g : Heights a') :
      consistent (f.onRay d i r) (f.onRay e j s) (g.onRay d i r) (g.onRay e j s) := by
    subst a'
    exact read_order f g h
  exact aux _ _ (sameOver _ hk _) x y

end
end HardPetal.Surface
#print axioms HardPetal.Surface.sameOrder
