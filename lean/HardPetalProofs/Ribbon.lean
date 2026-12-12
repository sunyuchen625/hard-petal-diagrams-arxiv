import Proofs
namespace PetalProjection
open ReturnGrid

/-- A dart at a double point records its passage and whether it points out of the vertex. -/
structure Dart (m : ℕ) where
  label : Fin m
  firstPass : Bool
  outgoing : Bool
  deriving DecidableEq

/-- The undirected edge involution joins consecutive visits on the two oriented passes. -/
def edgeMate {m : ℕ} (d : Dart m) : Dart m :=
  if d.outgoing then
    if h : d.label.val+1<m then ⟨⟨d.label.val+1,h⟩,d.firstPass,false⟩
    else ⟨⟨0,by have:=d.label.isLt; omega⟩,!d.firstPass,false⟩
  else if h : 0<d.label.val then ⟨⟨d.label.val-1,by omega⟩,d.firstPass,true⟩
    else ⟨⟨m-1,by have:=d.label.isLt; omega⟩,!d.firstPass,true⟩

theorem mateTwice {m : ℕ} (d : Dart m) : edgeMate (edgeMate d)=d := by
  obtain ⟨⟨r,hr⟩,p,o⟩:=d
  cases o <;> by_cases h:r+1<m <;> by_cases g:0<r <;>
    simp [edgeMate,h,g] <;> (repeat' split) <;> simp_all <;>
    omega

/-- Counterclockwise successor, with positive cyclic order over-out, under-out, over-in, under-in. -/
def vertexTurn {m : ℕ} (positive firstOverAt : Fin m → Bool) (d : Dart m) : Dart m :=
  let over := d.firstPass == firstOverAt d.label
  let flipDirection := if positive d.label then !over else over
  ⟨d.label,!d.firstPass,if flipDirection then !d.outgoing else d.outgoing⟩

def faceWalk {m : ℕ} (positive firstOverAt : Fin m → Bool) (d : Dart m) :=
  vertexTurn positive firstOverAt (edgeMate d)

def polygonOver (k : ℕ) (b : Branch) (r : Fin (2*k+1)) : Bool :=
  let p:=labelPair b k r.val
  firstOver p.1 p.2 b (layout k b)
def polygonPositive (k : ℕ) (b : Branch) (r : Fin (2*k+1)) : Bool :=
  let p:=labelPair b k r.val
  decide (0<crossSign (edge b (layout k b) p.1) (edge b (layout k b) p.2))

theorem rotationAndFaceWalk (k : ℕ) (hk : 1≤k) (b : Branch) :
    let S:=fun (_ : Fin (2*k+1))=>decide (0<signFor b)
    let O:=fun (r : Fin (2*k+1))=>tileOver b (laneAfter r.val true)
    vertexTurn (polygonPositive k b) (polygonOver k b)=vertexTurn S O ∧
    ∀n : ℕ, (faceWalk (polygonPositive k b) (polygonOver k b))^[n] = (faceWalk S O)^[n] := by
  dsimp only
  have hO : polygonOver k b = fun r=>tileOver b (laneAfter r.val true) := by
    funext r; exact (sameReading k hk b r).1
  have hS : polygonPositive k b = fun _=>decide (0<signFor b) := by
    funext r; dsimp only [polygonPositive]; rw [(sameReading k hk b r).2]
  rw [hO,hS]; exact ⟨rfl,fun _=>rfl⟩
end PetalProjection
#print axioms PetalProjection.mateTwice
#print axioms PetalProjection.rotationAndFaceWalk
