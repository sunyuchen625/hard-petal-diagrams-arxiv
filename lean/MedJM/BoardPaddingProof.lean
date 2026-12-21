import BoardPadding

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {n k i j a b m : ℕ} {p q : Word}

@[simp] theorem end_length (p : Word) (a b : ℕ) :
    (atEnd p a b).length=p.length+2 := by simp [atEnd]

theorem end_height (l : i<p.length) (a b : ℕ) :
    heights (atEnd p a b) i = moved p (min a b) i := by
  rw [height_at (by rw [end_length];omega),moved,Nat.mod_eq_of_lt l,getElem!_pos p _ l]
  simp [atEnd,List.getElem_append_left,l]

theorem first_entry (p : Word) (a b : ℕ) : heights (atEnd p a b) p.length = a := by
  rw [height_at (by rw [end_length];omega)]
  simp [atEnd,List.getElem_append_right]

theorem last_entry (p : Word) (a b : ℕ) : heights (atEnd p a b) (p.length+1) = b := by
  rw [height_at (by rw [end_length];omega)]
  simp [atEnd,List.getElem_append_right]

theorem gap_cols (o : (k+1)%2=1) (l : i<k) :
    ¬span (firstCols (k+1) k) (lastCols (k+1) (k+2)) (firstCols (k+1) i) := by
  have g : firstCols (k+1) i≠firstCols (k+1) k := fun e =>
    l.ne ((first_row o).uniq (by omega) (by omega) e)
  have e : lastCols (k+1) (k+2)=firstCols (k+1) k+1 := by
    rw [final_pos o,old_pos o];ring
  rw [e]
  rw [old_pos o] at g ⊢
  have r : ((↑((k+1)/2):ℝ)+1) ≤ (↑((k+1)/2):ℝ)+1+1 := by linarith
  rw [span,min_eq_left r,max_eq_right r]
  unfold firstCols at g ⊢
  norm_cast
  norm_cast at g
  unfold extend at g ⊢
  split_ifs at * <;> omega

theorem gap_height (e : a+1=b ∨ b+1=a) (t : ℕ) : ¬span (↑a) (↑b) (↑(gShift (min a b) t)) := by
  rcases e with e|e
  · rw [span,min_eq_left (by exact_mod_cast (show a≤b by omega) : (a:ℝ)≤b),
      max_eq_right (by exact_mod_cast (show a≤b by omega) : (a:ℝ)≤b)]
    norm_cast;unfold gShift; split <;> omega
  rw [span,min_eq_right (by exact_mod_cast (show b≤a by omega) : (b:ℝ)≤a),
    max_eq_left (by exact_mod_cast (show b≤a by omega) : (b:ℝ)≤a)]
  norm_cast;unfold gShift;split <;> omega

theorem adds (hp : IsPetalWord p) (hq : IsPetalWord (atEnd p a b))
    (e : a+1=b ∨ b+1=a) (l : p.length=k+1) :
    Added k (firstCols p.length) (moved p (min a b)) (lastCols p.length)
      (heights (atEnd p a b)) := by
  have o : (k+1)%2=1 := by rw [←l];exact hp.1
  have len : (atEnd p a b).length=k+3 := by rw [end_length,l]
  refine ⟨by rw [←l];exact first_row hp.1,by rw [←l];exact moved_row hp _,
    by rw [l];exact last_row o,by rw [←len];exact row_height hq,
    fun i h => last_first hp.1 (by omega),fun i h => end_height (by omega) _ _,?_,?_,?_,?_⟩
  · rw [l,old_pos o,final_pos o];linarith
  · rw [l]; exact fun _ => gap_cols o
  · intro t _
    rw [show k+2=p.length+1 by omega,←l,first_entry,last_entry];exact gap_height e _
  · intro i _
    rw [←l,outside_pos,firstCols]
    exact Nat.cast_pos.mpr (by unfold extend;split <;> omega)

end
end HardPetal.Board
