import BoardIntervals

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open Sign (Joins Good Inside Outside)
variable {p q : Word} {m w i j a b c d k t n : ℕ}

def ex (i j k : ℕ) := if k=i then j else if k=j then i else k

def swapped (n i j k : ℕ) := cols n (ex i j (k%n))

theorem ex_lt (l : i<n) (g : j<n) (a : k<n) : ex i j k<n := by
  unfold ex;split_ifs <;> omega

theorem ex_invol (i j k : ℕ) : ex i j (ex i j k)=k := by
  unfold ex;split_ifs <;> omega

theorem swapped_eq (l : k<n) : swapped n i j k=cols n (ex i j k) :=
  by rw [swapped,Nat.mod_eq_of_lt l]

theorem swapped_symm (n i j : ℕ) : swapped n j i=swapped n i j := by
  funext k;unfold swapped ex;split_ifs <;> first | rfl | congr 1;omega

theorem Positions.row (e : Positions p m w i j) : Row p.length (swapped p.length i j) := by
  refine ⟨by simp [swapped],?_⟩
  intro k t u v d
  have h := e.left.1
  have g := e.right.1
  rw [swapped_eq u,swapped_eq v] at d
  have f := (row_col e.valid.1).uniq (ex_lt (by omega) (by omega) u) (ex_lt (by omega) (by omega) v) d
  simpa only [ex_invol] using congrArg (ex i j) f

theorem even_before (o : n%2=1) (h : k<n) (l : t<n) (u : k%2=0) (v : t%2=1) :
    cols n k<cols n t := by
  have z : n=2*(n/2)+1 := by omega
  rw [col_eq,col_eq,Nat.cast_lt,col_value z h,col_value z l]
  split_ifs <;> omega

theorem Positions.same_parity (e : Positions p m w i j) (k : ℕ) :
    ex i j k%2=k%2 := by
  have h := e.left.2
  have g := e.right.2
  unfold ex;split_ifs <;> omega

theorem Positions.turn (e : Positions p m w i j) :
    Pass p.length (cols p.length) (swapped p.length i j) (heights p) := by
  intro k l t g a b
  rw [swapped_eq l,swapped_eq g] at b
  have u := e.left.1
  have v := e.right.1
  have o := e.valid.1
  have h : k%2=1 ∧ t%2=1 := by
    by_cases c : k%2=t%2
    · by_contra y
      have d := e.left.2
      have f := e.right.2
      rw [show ex i j k=k by unfold ex;split_ifs <;> omega,
          show ex i j t=t by unfold ex;split_ifs <;> omega] at b
      exact (not_le.mpr a) b.le
    by_cases r : k%2=0
    · have s := even_before o (ex_lt (by omega) (by omega) l : ex i j k<p.length)
        (ex_lt (by omega) (by omega) g : ex i j t<p.length)
        (by rw [e.same_parity];omega) (by rw [e.same_parity];omega)
      exact (not_le.mpr b s.le).elim
    exact (not_le.mpr a (even_before o g l (by omega) (by omega)).le).elim
  have r : Spot p k := ⟨by omega,h.1⟩
  have s : Spot p t := ⟨by omega,h.2⟩
  have ne : k≠t := by rintro rfl;exact a.false
  by_cases d : k=i ∨ k=j
  · exact featured_separate e r s ne d
  by_cases f : t=i ∨ t=j
  · exact (featured_separate e s r ne.symm f).symm
  rw [show ex i j k=k by unfold ex;split_ifs <;> omega,
      show ex i j t=t by unfold ex;split_ifs <;> omega] at b
  exact (not_le.mpr a b.le).elim

theorem Positions.exchange_cols (e : Positions p m w i j) :
    Iso (lattice p) (board p.length (swapped p.length i j) (heights p)) :=
  exchange (row_col e.valid.1) e.row (row_height e.valid) e.turn

end
end HardPetal.Board
