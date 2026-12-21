import StrandRaw

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Grid Chords
variable {b : Bool} {m : ℕ} (l : Shape N D m b)

open Board (cols heights scaleY)

def atRow (N D j : ℕ) := D*(j+1)%N

include l in
theorem origin (j : ℕ) : past N D (atRow N D j)=D*j%N := by
  rw [atRow,Nat.mul_succ,past,Nat.mod_add_mod]
  exact past_step l.bounds.2.2.1

theorem col_match (j : ℕ) : (frame l).c (atRow N D j)=cols N j := by
  have a := l.bounds
  change (Grid.row _ _ : ℝ)=_
  rw [origin l, l.row_eq (Nat.mod_lt _ (by omega)),Board.col_eq,Board.col,
    Nat.mul_comm j, show Board.jump N=d N by rfl]
  congr 1
  rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←Nat.mul_assoc]
  exact l.product.mul_right j

theorem col_after (j : ℕ) : (frame l).c (atRow N D j+D)=cols N (j+1) := by
  rw [←col_match l]
  change (Grid.row _ _ : ℝ)=(Grid.row _ _ : ℝ)
  rw [origin l,past_step l.bounds.2.2.1,atRow,Nat.mod_mod]

include l in
theorem row_match (j : ℕ) :
    scaleY (heights (stride N D)) j=tick (D*j%N) := by
  have t := l.bounds
  have u : j%(stride N D).length<(stride N D).length := Nat.mod_lt _ (by simp;omega)
  rw [scaleY,Board.heights,getElem!_pos (stride N D) _ u]
  simp only [stride,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
  rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod]
  rfl

include l in
theorem hit (h : i<N) : ∃ j<N, atRow N D j=i := by
  have big := l.bounds.2.2.1
  let p := stride N D
  let y := past N D i
  have a : y<N := Nat.mod_lt _ (by omega)
  have r := l.index a
  have k : p.idxOf y<N := by
    rw [show N=p.length from (stride_length ..).symm]
    exact List.idxOf_lt_length_iff.mpr (List.count_pos_iff.mp
      (show 0<List.count y p by
        rw [l.word.2.2 _ (by simpa [p] using a)];decide))
  refine ⟨_,k,?_⟩
  rw [atRow,Nat.mul_succ,←Nat.mod_add_mod,
    show D*p.idxOf y%N=past N D i from r,ahead big h]

def piece (x y : Board.Labels) (j : ℕ) :=
  bar (x j) (x (j+1)) (y (j+1)) 0 ∪ rail (x j) 1 (y j) (y (j+1))

theorem at_piece (j : ℕ) : (frame l).cell (atRow N D j)=
    piece (cols N) (scaleY (heights (stride N D))) j := by
  rw [Web.cell,origin l,col_match l,col_after l,piece,row_match l,row_match l,turn]
  rfl

end
end HardPetal.Strand
