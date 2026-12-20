import WarpActual

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

open ReturnGrid
variable {k : ℕ}

theorem Linear.to_braid {N m n : ℕ} {b : Bool} (l : Linear N m b)
    (size : N=2*n+1) :
    Iso (range (embed n)) (closed (List.replicate (Grid.turns 2 m b) b)) := by
  rw [l.raw_eq size,←l.reading]
  exact l.frame.to_closed

def over : Branch → Bool
  | .plus => true
  | .minus => false

def standard (k : ℕ) (b : Branch) := closed (List.replicate (2*k+1) (over b))

/-- An actual compactly supported ambient PL motion, starting
from the coordinates of the grid. No surface placement is supplied. -/
theorem doubling (h : 1≤k) (b : Branch) :
    Iso (range (embed (layout k b).n.toNat)) (standard k b) := by
  cases b
  · have l : Linear (2*(2*k)+1) k true := ⟨by omega,le_rfl,h,rfl⟩
    have e : (layout k .plus).n.toNat=2*k := by simp [layout];omega
    rw [e]
    exact l.to_braid rfl
  · have l : Linear (2*(2*k+1)+1) (k+1) false :=
      ⟨by omega,le_rfl,by omega,by simp;omega⟩
    have e : (layout k .minus).n.toNat=2*k+1 := by simp [layout];omega
    rw [e]
    have t := l.to_braid (n:=2*k+1) rfl
    rw [show Grid.turns 2 (k+1) false=2*k+1 by simp [Grid.turns];omega] at t
    exact t

end
end HardPetal.Warp
#print axioms HardPetal.Warp.doubling
