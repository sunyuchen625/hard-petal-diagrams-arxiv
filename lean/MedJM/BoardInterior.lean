import BoardRowSpan

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open Sign (Joins Good Inside Outside)
variable {p q : Word} {m w i j a b c d k t n : ℕ}

theorem Positions.pass (e : Positions p m w i j) (h : ¬touch p m w i j)
    (r : ¬touch p m w j i) :
    Pass p.length (spin p.length (heights p) 1)
      (spin p.length (heights (p.map (swapMW m w))) 1) (swapped p.length i j) := by
  intro k l t g s u
  rw [dual_height,dual_height,Nat.cast_lt] at s
  rw [dual_change e.valid,dual_change e.valid,Nat.cast_lt] at u
  have f := inversion e.gap s u
  rcases e.locate_rows l g f with ⟨a,b⟩|⟨a,b⟩
  · exact nested e.valid.1 e.ne e.left e.right a b f h r
  exact (nested e.valid.1 e.ne e.left e.right a b f.symm h r).symm

theorem Positions.interior (e : Positions p m w i j) (v : IsPetalWord (p.map (swapMW m w)))
    (h : ¬touch p m w i j) (r : ¬touch p m w j i) :
    Iso (diagram p) (diagram (p.map (swapMW m w))) := by
  have l : 2≤p.length := by have := e.lim;have := e.gap;omega
  rw [normal l,normal (by simpa)]
  have d := (e.swap v).exchange_cols
  rw [List.length_map,swapped_symm _ i j] at d
  have u := row_height v
  rw [List.length_map] at u
  refine e.exchange_cols.trans (Iso.trans ?_ d.symm)
  exact dual_iso e.row (row_height e.valid) e.row u
    (exchange ((row_height e.valid).spin_row _) (u.spin_row _) e.row (e.pass h r))

end
end HardPetal.Board
