import DrawingFigureWrap
import DrawingSubdivide

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Four
open FigureEight
def gate (i x y z : ℤ) : Lines :=
  let u := if i=0 then -8 else 8*i-6
  let v := if i=7 then 56 else 8*i-2
  [railE x u v,railE y u v,railE z u v]

def underE (i a b : ℤ) : Edge := ((2*a,8*i-2,2),(2*b,8*i+2,2))

def idle (i a b : ℤ) := [underE i a a,underE i b b]

def source : Lines :=
  bars 1 ++ idle 0 5 6 ++ idle 1 4 6 ++ idle 2 1 6 ++ idle 3 1 2 ++ idle 4 1 3 ++
  idle 5 1 5 ++ idle 6 0 5 ++
  gate 0 0 5 6 ++ gate 1 4 5 6 ++ gate 2 1 4 6 ++ gate 3 1 2 6 ++
  gate 4 1 2 3 ++ gate 5 1 3 5 ++ gate 6 0 1 5 ++ gate 7 0 5 6 ++
  endE 0 (-8) 56 ++ endE 5 (-8) 56 ++ endE 6 (-8) 56

def rest :=
  idle 0 1 2 ++ [underE 1 0 1,underE 1 2 2] ++ idle 2 0 2 ++ idle 3 0 1 ++
  [underE 4 0 0,underE 4 2 1,underE 5 0 1,underE 5 2 2,underE 6 0 0,underE 6 2 1] ++
  (List.range 8).flatMap (fun i => gate i 0 1 2) ++
  endE 0 (-8) 56 ++ endE 1 (-8) 56 ++ endE 2 (-8) 56

def ranked (z : ℤ) : Lines :=
  course 0 0 0 1 z ++ runE 1 0 1 1 ++ course 1 1 2 1 z ++ course 2 2 3 1 z ++
  runE 1 2 4 1 ++ runE 1 0 5 1 ++ runE 1 2 6 1 ++ rest

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem repartition : shape (ends 1)=shape source :=
  as_drawn (by decide +kernel)

theorem order : Iso (shape source) (shape (ranked 0)) :=
  motion (d:=.X) (by decide +kernel)

theorem flatten : Iso (shape (ranked 0)) (shape (ranked 2)) :=
  motion (d:=.Z) (by decide +kernel)

end Four
end HardPetal.Drawing
