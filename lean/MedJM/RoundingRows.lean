import RoundingCrossing

/- S3, read from both editions. Coordinates are in the unscaled
row variable. True denotes an overpass. -/
namespace PetalProjection.Rounded

abbrev Triple := ℤ × ℤ × ℤ

def columns (k : ℤ) : List (Triple × Triple) := [
  ((k,0,3*k+1),(3*k+2,0,k+1)),
  ((3*k+1,2*k+1,k+1),(k+1,2*k+2,3*k+3)),
  ((0,3*k+1,2*k+1),(0,k+1,2*k+2)),
  ((2*k+1,k+1,1),(2*k+2,3*k+3,1))]

def word9 : List ℕ := [0,2,4,6,8,1,3,5,7]
def columns9 : List ℤ := [0,5,1,6,2,7,3,8,4]
noncomputable def places : List Plane := [(5,3),(3,4),(6,7),(6,29/4),(10,29/4)]
def roles : List (Bool × Bool) := [(true,false),(false,true),(true,false),(false,true),(true,false)]

end PetalProjection.Rounded
