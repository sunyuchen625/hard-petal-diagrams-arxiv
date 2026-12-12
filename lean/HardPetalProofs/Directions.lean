import ParallelEdges
import Adjacent
import Mathlib.Tactic.SplitIfs
namespace PetalProjection
open ReturnGrid
inductive Dir | E | W | N | S deriving DecidableEq
def direction (e : Edge) : Dir :=
  if e.a.x<e.b.x then .E else if e.b.x<e.a.x then .W else if e.a.y<e.b.y then .N else .S
def opposite : Dir → Dir | .E => .W | .W => .E | .N => .S | .S => .N
set_option maxRecDepth 3000
private theorem oppositeOverlap {e f : Edge} (h : xy e.b=xy f.a)
    (he : (e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x))
    (hf : (f.a.x=f.b.x ∧ f.a.y≠f.b.y) ∨ (f.a.y=f.b.y ∧ f.a.x≠f.b.x))
    (ht : direction f = opposite (direction e)) : parallelOverlap e f := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [xy] at hx hy
  by_cases a : e.a.x<e.b.x <;> by_cases b : e.b.x<e.a.x <;> by_cases c : e.a.y<e.b.y <;>
    by_cases d : f.a.x<f.b.x <;> by_cases g : f.b.x<f.a.x <;> by_cases j : f.a.y<f.b.y <;>
    simp only [direction,a,b,c,d,g,j,↓reduceIte,opposite,reduceCtorEq] at ht <;> simp only [parallelOverlap,insideOverlap] <;> omega
theorem noBacktrack {k : Int} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i) :
    let l := layout k b
    direction (edge b l i) ≠ opposite (direction (edge b l (prev b l i))) := by
  let l := layout k b
  have n := neighbors hk b i hi
  have a := (axial hk b i hi).2
  have t := (axial hk b (prev b l i) n.1).2
  dsimp only
  intro h
  have eq := parallelFacts hk b (prev b l i) i n.1 hi (oppositeOverlap n.2.2.2.2 t a h)
  have ends := n.2.2.2.2
  change prev b (layout k b) i=i at eq
  rw [eq] at ends
  have px := congrArg Prod.fst ends; have py := congrArg Prod.snd ends
  dsimp [xy] at px py
  rcases a with a|a
  · exact a.2 py.symm
  · exact a.2 px.symm
end PetalProjection