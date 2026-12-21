import BoardSubstitute

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {n k i j a b m : ℕ} {p q : Word}

def extend (k i : ℕ) := if i≤k then i+1 else i+2

def firstCols (n : ℕ) (i : ℕ) : ℝ := extend (n/2) (col n i)
def lastCols (n : ℕ) := spin (n+2) (cols (n+2)) 2
def moved (p : Word) (m i : ℕ) : ℝ := gShift m p[i%p.length]!
def atEnd (p : Word) (a b : ℕ) := p.map (gShift (min a b)) ++ [a,b]

theorem ext_lt (k i j : ℕ) : extend k i<extend k j ↔ i<j := by
  unfold extend;split_ifs <;> omega

theorem shift_lt (m i j : ℕ) : gShift m i<gShift m j ↔ i<j := by
  unfold gShift;split_ifs <;> omega

theorem row_of_order {x X : Labels} (r : Row n x) (s : X n=X 0)
    (f : ∀ i<n, ∀ j<n, x i<x j ↔ X i<X j) : Row n X := by
  refine ⟨s,fun {i j} l k g => r.uniq l k ?_⟩
  exact le_antisymm (le_of_not_gt (fun e => g.not_gt ((f j k i l).mp e)))
    (le_of_not_gt (fun e => g.not_lt ((f i l j k).mp e)))

theorem order_cols (n i j : ℕ) :
    cols n i<cols n j ↔ firstCols n i<firstCols n j := by
  rw [col_eq,col_eq,firstCols,firstCols,Nat.cast_lt,Nat.cast_lt,ext_lt]

theorem order_heights (p : Word) (m i j : ℕ) :
    heights p i<heights p j ↔ moved p m i<moved p m j := by
  rw [heights,heights,moved,moved,Nat.cast_lt,Nat.cast_lt,shift_lt]

theorem first_row (o : n%2=1) : Row n (firstCols n) :=
  row_of_order (row_col o) (by simp [firstCols,col]) (fun _ _ _ _ => order_cols ..)

theorem moved_row (h : IsPetalWord p) (m : ℕ) : Row p.length (moved p m) :=
  row_of_order (row_height h) (by simp [moved]) (fun _ _ _ _ => order_heights ..)

theorem last_row (o : n%2=1) : Row (n+2) (lastCols n) :=
  (row_col (show (n+2)%2=1 by omega)).spin_row 2

theorem pad (h : IsPetalWord p) (m : ℕ) :
    Iso (lattice p) (board p.length (firstCols p.length) (moved p m)) := by
  refine (relabel (row_col h.1) (first_row h.1) (row_height h)
    (fun _ _ _ _ => (order_cols ..).mp)).trans ?_
  refine dual_iso (first_row h.1) (row_height h) (first_row h.1) (moved_row h _) ?_
  exact relabel ((row_height h).spin_row _) ((moved_row h m).spin_row _) (first_row h.1)
    (fun _ _ _ _ => (order_heights ..).mp)

theorem last_first (o : n%2=1) (l : i<n) : lastCols n i=firstCols n i := by
  have e : n=2*(n/2)+1 := by omega
  have h : n+2=2*(n/2+1)+1 := by omega
  rw [lastCols,spin,col_eq,Nat.mod_eq_of_lt (by omega : i+2<n+2),firstCols,Nat.cast_inj,
    col_value h (by omega),col_value e l]
  unfold extend;split_ifs <;> omega

theorem outside_pos (n : ℕ) : lastCols n n=0 := by
  simp [lastCols,spin,col_eq,col]

theorem final_pos (o : n%2=1) :
    lastCols n (n+1)=(↑(n/2):ℝ)+2 := by
  rw [lastCols,spin,col_eq,show (n+1+2)%(n+2)=1 by
    rw [show n+1+2=1+(n+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]]
  rw [col_value (show n+2=2*(n/2+1)+1 by omega) (by omega)]
  norm_num;ring

theorem old_pos (o : (k+1)%2=1) :
    firstCols (k+1) k=(↑((k+1)/2):ℝ)+1 := by
  rw [firstCols,col_value (show k+1=2*((k+1)/2)+1 by omega) (by omega)]
  have r : extend ((k+1)/2) (if k%2=0 then k/2 else (k+1)/2+1+k/2)=(k+1)/2+1 := by
    unfold extend;split_ifs <;> omega
  rw [r];push_cast;rfl

end
end HardPetal.Board
