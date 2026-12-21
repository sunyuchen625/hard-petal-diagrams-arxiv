import StrandBoard

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Grid Chords
variable {b : Bool} {m : ℕ} (l : Shape N D m b)

open Board

theorem part_eq (x y : Labels) (j : ℕ) :
    piece x y j=pin (x j) (y (j+1)) 1 ∪ flat (x j) (x (j+1)) (y (j+1)) ∪
    pin (x (j+1)) (y (j+1)) 1 ∪ rail (x j) 1 (y j) (y (j+1)) := by
  have t : arc (x j,y (j+1),1) (x j,y (j+1),0)=pin (x j) (y (j+1)) 1 := segment_symm ..
  simp only [piece,bar,zero_div,sub_zero,add_zero,t]

theorem regroup {x y : Labels} (a : Row N x) (t : y N=y 0) (p : V) :
    p∈board N x y ↔ ∃ j<N, p∈piece x y j := by
  have e (k j : ℕ) (r : k=j ∨ (k=N ∧ j=0)) :
      pin (x k) (y k) 1=pin (x j) (y j) 1 := by
    rcases r with rfl|⟨rfl,rfl⟩
    · rfl
    rw [a.seam,t]
  rw [in_board]
  simp only [part_eq,cell,top,mem_union]
  constructor
  · rintro ⟨j,h,(((q|q)|q)|q)⟩
    · let k := if j=0 then N-1 else j-1
      have r : k+1=j ∨ k+1=N ∧ j=0 := by unfold k;split <;> omega
      rw [←e _ _ r] at q
      exact ⟨k,by unfold k;split <;> omega,.inl (.inr q)⟩
    · exact ⟨j,h,.inr q⟩
    · exact ⟨j,h,.inl (.inl (.inl q))⟩
    · exact ⟨j,h,.inl (.inl (.inr q))⟩
  rintro ⟨j,h,(((q|q)|q)|q)⟩
  · exact ⟨j,h,.inl (.inr q)⟩
  · exact ⟨j,h,.inr q⟩
  · let k := if j+1=N then 0 else j+1
    have r : j+1=k ∨ j+1=N ∧ k=0 := by unfold k;split <;> omega
    rw [e _ _ r] at q
    exact ⟨k,by unfold k;split <;> omega,.inl (.inl (.inl q))⟩
  exact ⟨j,h,.inl (.inl (.inr q))⟩

theorem scaled : Iso (diagram (stride N D)) (frame l).raw := by
  have k := l.bounds
  rw [normal (by simp;omega),lattice,stride_length]
  have a := row_col (show N%2=1 by omega)
  have u : Row N (heights (stride N D)) := by simpa using row_height l.word
  have e : board N (cols N) (scaleY (heights (stride N D)))=(frame l).raw := by
    ext p
    rw [regroup a (by rw [scaleY,scaleY,u.seam]),Web.raw_iff]
    constructor
    · rintro ⟨j,_,q⟩
      exact ⟨atRow N D j,Nat.mod_lt _ (by omega),by rwa [at_piece]⟩
    rintro ⟨i,h,q⟩
    obtain ⟨j,c,rfl⟩ := hit l h
    exact ⟨j,c,by rwa [←at_piece l]⟩
  rw [←e]
  exact stretch a u

include l in
/-- Explicit relative PL proof of the larger-step braid construction,
including its cyclic cut and the straight parts between crossings. -/
theorem geometric : Iso (diagram (stride N D))
    (closure D (List.replicate (turns D m b) b)) := by
  rw [←reading l]
  exact (scaled l).trans (trace l).to_closed

end
end HardPetal.Strand
