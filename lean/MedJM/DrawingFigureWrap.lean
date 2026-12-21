import DrawingFigureGrid

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Four
open FigureEight
def bars (d : ℤ) : Lines :=
  runE 0 4 0 d ++ runE 5 1 1 d ++ runE 4 2 2 d ++ runE 6 3 3 d ++
  runE 2 5 4 d ++ runE 3 0 5 d ++ runE 1 6 6 d

def middle (d : ℤ) : Lines :=
  bars d ++ [railE 4 (2*d) (16-2*d),railE 2 (16+2*d) (32-2*d),
    railE 1 (8+2*d) (48-2*d),railE 3 (24+2*d) (40-2*d)]

def raw5 := railE 5 8 32
def raw6 := railE 6 24 48
def raw0 := railE 0 0 40

def ends (d : ℤ) : Lines :=
  middle d ++ bendE 5 (8-2*d) (32+2*d) (-8) 56 ++
    bendE 6 (24-2*d) (48+2*d) (-8) 56 ++ bendE 0 (0-2*d) (40+2*d) (-8) 56

def rest5 := middle 0 ++ [raw6,raw0]
def rest6 := middle 0 ++ bendE 5 8 32 (-8) 56 ++ [raw0]
def rest0 := middle 0 ++ bendE 5 8 32 (-8) 56 ++ bendE 6 24 48 (-8) 56

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem wrap : Iso (shape original) (shape (ends 0)) := by
  have c := detour (x:=5) (a:=8) (b:=32) (L:=-8) (R:=56)
    (by decide) (by decide) (by decide) (l:=rest5) (by decide +kernel)
  have d := detour (x:=6) (a:=24) (b:=48) (L:=-8) (R:=56)
    (by decide) (by decide) (by decide) (l:=rest6) (by decide +kernel)
  have e := detour (x:=0) (a:=0) (b:=40) (L:=-8) (R:=56)
    (by decide) (by decide) (by decide) (l:=rest0) (by decide +kernel)
  rw [traced (l:=original) (r:=rest5++[raw5]) (by decide +kernel)]
  refine c.trans ?_
  rw [traced (l:=rest5++bendE 5 8 32 (-8) 56) (r:=rest6++[raw6]) (by decide +kernel)]
  refine d.trans ?_
  rw [traced (l:=rest6++bendE 6 24 48 (-8) 56) (r:=rest0++[raw0]) (by decide +kernel)]
  exact e

theorem slant : Iso (shape (ends 0)) (shape (ends 1)) :=
  motion (d:=.Y) (by decide +kernel)

end Four
end HardPetal.Drawing
