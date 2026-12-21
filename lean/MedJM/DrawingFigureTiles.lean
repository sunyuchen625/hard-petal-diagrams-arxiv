import DrawingBlocks

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Four
open FigureEight
/-- In (time, lane, depth) coordinates the moving strand passes
in front of the other one. The unused lane is straight. -/
noncomputable def over (t : ℝ) (b : Bool) :=
  bar 1 (if b then 0 else 2) t 1

noncomputable def under (t : ℝ) (b : Bool) :=
  arc ((if b then 0 else 2),t-1,1) (1,t+1,1)

noncomputable def third (t : ℝ) (b : Bool) :=
  rail (if b then 2 else 0) 1 (t-1) (t+1)

noncomputable def tile (t : ℝ) (b : Bool) :=
  over t b ∪ under t b ∪ third t b

def letter (i : ℤ) (b : Bool) : Lines :=
  let a := if b then 0 else 2
  let c := if b then 2 else 0
  runE 1 a i 1 ++ [((2*a,8*i-2,2),(2,8*i+2,2)),railE c (8*i-2) (8*i+2)]

def straights (a b : ℤ) : Lines := [railE 0 a b,railE 1 a b,railE 2 a b]

def clasp : Lines := endE 0 (-8) 56 ++ endE 1 (-8) 56 ++ endE 2 (-8) 56

theorem put (i : ℤ) (b : Bool) :
    shape (letter i b)=tile (4*i) b := by
  unfold letter
  rw [append,run_eq,cons,tail,line_rail]
  cases b <;>
    norm_num [line,here,tile,over,under,third,rail,union_assoc] <;> ring_nf

theorem straight (a b : ℤ) : shape (straights a b)=Strand.band 3 (a/2) (b/2) := by
  have e : Iio (3:ℕ)={0,1,2} := by ext; simp;omega
  unfold straights Strand.band
  rw [cons,cons,tail,e,line_rail,line_rail,line_rail]
  simp

theorem return_wires : shape clasp=Strand.clasp 3 (-4) 28 := by
  have e : Iio (3:ℕ)={0,1,2} := by ext; simp;omega
  rw [clasp,append,append,end_eq,end_eq,end_eq,Strand.clasp,e]
  norm_num [union_assoc]

end Four
end HardPetal.Drawing
