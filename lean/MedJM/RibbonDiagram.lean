import RibbonStrips

/-! Two independent heights on the actual labelled cores of the
polygon and braid. Derive the ordering for the common subdivision;
there is no input ordering all points of the two curves. -/
namespace HardPetal.Bridge
open AmbientTriangle Motion Atlas Joint PetalProjection ReturnGrid Vertical Surface Set
noncomputable section

variable {S : Type*} [TopologicalSpace S] {c : Placement S}
variable {k : ℕ} {b : Branch} {m : ℕ}

/-- A single flat patch for the target projection. -/
def Flat (i : Inputs c k b) :=
  ∃ z : ℝ, ∀ d j r, (c.pos (i.v.draw (ray d j r))).2.2=z

abbrev Leg (m : ℕ) := Dart m × Bool

def sample (i : Inputs c k b) (x : Heights (polygonOver k b)) (y : Heights (braidOver k b))
    (d : Leg (2*k+1)) (r : UnitSeg) : Mark :=
  let p := c.pos (i.v.draw (ray d.1 d.2 r))
  ⟨p.1,p.2.1,x.onRay d.1 d.2 r,y.onRay d.1 d.2 r⟩

theorem inOrder (hk : 1≤k) (i : Inputs c k b) (a : Flat i)
    (x : Heights (polygonOver k b)) (y : Heights (braidOver k b))
    (d e : Leg (2*k+1)) (r s : UnitSeg) :
    Vertical.Order (sample i x y d r) (sample i x y e s) := by
  intro u v
  obtain ⟨z,w⟩ := a
  have eq : i.v.draw (ray d.1 d.2 r)=i.v.draw (ray e.1 e.2 s) :=
    c.one (Prod.ext u (Prod.ext v ((w _ _ _).trans (w _ _ _).symm)))
  exact sameOrder hk x y (classify i.v eq)

theorem together (hk : 1≤k) (i : Inputs c k b) (a : Flat i)
    (x : Heights (polygonOver k b)) (y : Heights (braidOver k b)) :
    ∃ l : List Strip, Ordered l ∧
      ∀ p, Trace l p ↔ ∃ d r, sample i x y d r=p := by
  obtain ⟨l,w⟩ := strands (f:=sample i x y)
    (fun d => (projected i.right d.1 d.2).1) (fun d => (projected i.right d.1 d.2).2)
    (fun d => x.poly d.1 d.2) (fun d => y.poly d.1 d.2)
  refine ⟨l,?_,w⟩
  intro p q hp hq
  obtain ⟨d,r,rfl⟩ := (w p).mp hp
  obtain ⟨e,s,rfl⟩ := (w q).mp hq
  exact inOrder hk i a x y d e r s

def locus (c : Placement S) {t : Dart m → Dart m} {o : Fin m → Bool}
    (P : Surface.Atlas t S) (X : Heights o) (a : ℝ) :=
  {w : Shell c | ∃ d j r, ∃ z : Level, z.val=X.onRay d j r/a ∧ surface c z (P.draw (ray d j r))=w}

def fits {o : Fin m → Bool} (X : Heights o) (a : ℝ) :=
  ∀ d j r, |X.onRay d j r/a|≤1

theorem reaches {t : Dart m → Dart m} {o : Fin m → Bool}
    (P : Surface.Atlas t S) (X : Heights o) {a : ℝ} (f : fits X a)
    (d : Dart m) (j : Bool) (r : UnitSeg) :
    surface c (level _ (f d j r)) (P.draw (ray d j r)) ∈ locus c P X a :=
  ⟨d,j,r,_,rfl,rfl⟩

end
end HardPetal.Bridge
#print axioms HardPetal.Bridge.together
