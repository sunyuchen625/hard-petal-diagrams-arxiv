import ArrayTypes

/- Unnumbered arrays of Sections 3 and S1–S3 in both editions.
Table row heights in the rectangles are stored in quarter rows. -/
namespace HardPetal.MedJM.Display
open ReturnGrid

def layerRows : List (List ℕ) := [
  [0,9,0,0],
  [0,9,1584,0],
  [0,9,1628,240786],
  [7,171,2002,252902],
  [14,1503,45375,388492]]

def residues : List (ℕ × ℕ) := [(7,8),(5,6),(3,4),(1,2),(28,0)]

def exceptions : List ExceptionRow := [
  ⟨9,(0,3),(2,8),(5,4),5,(1,7)⟩,
  ⟨9,(3,6),(3,7),(8,4),8,(6,0)⟩,
  ⟨11,(2,10),(0,7),(4,6),6,(10,2)⟩,
  ⟨11,(3,9),(3,7),(5,4),5,(6,10)⟩,
  ⟨15,(4,10),(3,7),(6,4),6,(6,14)⟩]

def gridRows (k m : ℤ) := (((4*m+3,k),(4*m+3,k)),
  ((4*m+4,k-1),(4*m+2,k)))

def frame (k : ℤ) (l : Parameters) : Action → Frame
  | .raiseBar => box .x l.o (l.a,l.b) (1,l.h) (l.a,1) (l.b,1)
  | .moveRight => box .z l.h (l.o,l.X) (l.a,l.b) (l.o,l.a) (l.o,l.b)
  | .shift => box .z l.h (l.o,l.X) (l.u,l.shift) (l.o,l.u) (l.X,l.u)
  | .floor => box .y 0 (l.p,l.Y) (0,l.g) (l.p,0) (l.Y,l.g)
  | .top => box .y l.top (k,(3*k)) (0,3) ((3*k),1) ((3*k),3)

def ascending (n j : ℤ) := [
  ((col n (j),8*j),(col n (j),8*j+8)),
  ((col n (j),8*j+8),(col n (j+1),8*j+8)),
  ((col n (n+j),8*j+4),(col n (n+j+1),8*j+4)),
  ((col n (n+j+1),8*j+4),(col n (n+j+1),8*j+12))]

end HardPetal.MedJM.Display
