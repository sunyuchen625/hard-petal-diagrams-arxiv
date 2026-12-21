import DrawingFigureSort
import DrawingFigureTiles

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Four
open FigureEight
/-- Closure of the three-strand word. True gives a descending
overpass in the bottom two lanes. False gives an ascending overpass
in the top two. -/
noncomputable def braid (s : ℝ) : List (ℝ × Bool) → Set V
  | [] => Strand.band 3 s 28
  | (t,b)::r => Strand.band 3 s (t-1) ∪ tile t b ∪ braid (t+1) r

noncomputable def schedule : List (ℝ × Bool) := [(4,true),(16,false),(20,true),(24,false)]

noncomputable def closure := braid (-4) schedule ∪ Strand.clasp 3 (-4) 28

def standard := straights (-8) 6 ++ letter 1 true ++
  (straights 10 30 ++ letter 4 false ++
  (straights 34 38 ++ letter 5 true ++
  (straights 42 46 ++ letter 6 false ++ straights 50 56))) ++ clasp

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem standard_eq : shape standard=closure := by
  simp only [standard,append,straight,put,return_wires,closure,schedule,braid]
  norm_num

theorem align : shape (ranked 2)=shape standard :=
  as_drawn (by decide +kernel)

theorem geometric : Iso (Board.diagram target) closure := by
  rw [←standard_eq,←align]
  exact grid.trans (wrap.trans (slant.trans (by rw [repartition];exact order.trans flatten)))

end Four
end HardPetal.Drawing
