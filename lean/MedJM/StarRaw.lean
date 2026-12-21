import StarSlopes

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

/-- Put a point on the line over O. Plane coordinates are (z,x), so
(z,x,y) is positively oriented. -/
def over (O : Petal.Plane) (h : ℝ) : V := (O.2,h,O.1)
def direction (O : Petal.Plane) (A : ℕ → V) (i : ℕ) := view (A i)-O

def strokes (n : ℕ) (O : Petal.Plane) (h : Labels) (A B : ℕ → V) :=
  ⋃ i∈slots (2*n+1), arc (over O (h i)) (A i) ∪ arc (over O (h (i+1))) (B i)

/-- The input is given by the actual segments incident to a transverse
multiple crossing and the connecting polygonal arcs. In particular no
word, slope chart, short chords, filled regions or ambient motions occur
in the specification. -/
structure Raw (n : ℕ) (K : Set V) where
  count : 1≤n
  center : Petal.Plane
  height : Labels
  distinct : Row (2*n+1) height
  left : ℕ → V
  right : ℕ → V
  local_order : Neighbors n (direction center left) (direction center right)
  outer : ℕ → Set V
  simple : ∀ i<2*n+1, Plain (left i) (right i) (outer i)
  apart : ∀ i<2*n+1, ∀ j<2*n+1, i≠j → Disjoint (view '' outer i) (view '' outer j)
  touch : ∀ i<2*n+1, Seam (outer i) (strokes n center height left right) {left i,right i}
  trace : K=strokes n center height left right ∪ ⋃ i∈slots (2*n+1), outer i

namespace Raw
variable (p : Raw n K)

abbrev L := direction p.center p.left
abbrev R := direction p.center p.right
abbrev word := scan (2*n+1) p.height

theorem valid : IsPetalWord p.word := scan_valid p.distinct (by omega)
theorem length : p.word.length=2*n+1 := scan_length ..

include p in
theorem poly : Poly K := by
  rw [p.trace]
  exact .join (.finite (finite_Iio _) fun _ _ => .join (.line ..) (.line ..))
    (.finite (finite_Iio _) fun i v => (p.simple i v).poly)

theorem ordered : Increasing n p.L := fun _ _ => p.local_order.order

def reach (m : Axes) (i : ℕ) (t : ℝ) :=
  if t=0 then (m.act (p.L i)).2 / ((fan n).a i-n)
  else (m.act (p.R i)).2 / ((fan n).b i-n)

variable {m : Axes}
theorem reach_pos (k : Fits m n p.L) (i : ℕ) (a : i<2*n+1) (t : ℝ) (v : Tip t) :
    0 < p.reach m i t := by
  rcases v with rfl|rfl
  · simpa [reach] using k.out_pos a
  simpa [reach] using k.in_pos p.local_order p.count a

def germs (k : Fits m n p.L) : Germs n where
  h := p.height
  row := p.distinct
  d := slopes m n p.L
  pencil := k.order p.ordered
  reach := p.reach m
  pos := p.reach_pos k
  rise i t := if t=0 then ((p.left i).2.1-p.height i)/p.reach m i 0
    else ((p.right i).2.1-p.height (i+1))/p.reach m i 1

end Raw


end
end HardPetal.Petal.Fill.Star
