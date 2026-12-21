import BoardWord

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {p q : Word} {n k i : ℕ}

theorem pos_spin (h : IsPetalWord p) (k : ℕ) :
    heights (rotPos k p)=spin p.length (heights p) k := by
  funext i
  simp only [heights,spin,rotPos_length]
  have a := Nat.mod_lt i h.2.1
  have b : i%p.length<(rotPos k p).length := by rwa [rotPos_length]
  rw [getElem!_pos (rotPos k p) _ b,rotPos_getElem h.2.1,Nat.mod_mod,
    getElem!_pos p _ (Nat.mod_lt _ h.2.1)]
  simp only [Nat.mod_add_mod]

theorem phase_spin (n k : ℕ) :
    spin n (cols n) k=phase n (fun i => i*jump n) (k*jump n) := by
  funext i
  rw [spin,col_eq,col,Nat.mod_mul_mod,phase,Nat.add_mul]

theorem recut (h : IsPetalWord p) (c : CyclicEq p q) : Iso (diagram p) (diagram q) := by
  obtain ⟨k,rfl⟩ := c
  unfold diagram
  rw [rotPos_length]
  split
  · exact reflexive (.join (.join (.join (.line ..) (.line ..)) (.line ..)) (.line ..))
  have t : 2≤p.length := by have := h.2.1;omega
  unfold lattice
  rw [rotPos_length,pos_spin h,←rotate (row_col h.1) (row_height h) k,phase_spin]
  exact (phases t (row_col h.1) ((row_height h).spin_row _) _).symm

theorem height_change (h : IsPetalWord p) (k : ℕ) :
    spin p.length (heights p) k=phase p.length (fun i => p[(i+k)%p.length]!) 0 := by
  funext i
  simp only [spin,heights,phase,Nat.mod_mod,Nat.add_zero,Nat.mod_eq_of_lt (height_index h _)]

theorem rotate_height (h : IsPetalWord p) : Iso (diagram p) (diagram (rotHeight p)) := by
  unfold diagram
  rw [rotHeight_length]
  split
  · exact reflexive (.join (.join (.join (.line ..) (.line ..)) (.line ..)) (.line ..))
  have t : 2≤p.length := by have := h.2.1;omega
  have g := row_height h.rotHeight
  rw [rotHeight_length] at g
  unfold lattice
  rw [rotHeight_length]
  apply dual_iso (row_col h.1) (row_height h) (row_col h.1) g
  have eq : spin p.length (heights (rotHeight p)) 1 =
      phase p.length (fun i => p[(i+1)%p.length]!) 1 := by
    funext i
    have d := Nat.mod_lt (i+1) h.2.1
    rw [spin,height_at (by rwa [rotHeight_length]),phase,getElem!_pos p _ d]
    simp only [rotHeight,List.getElem_map]
  have r := (row_height h).spin_row 1
  rw [height_change h] at r
  rw [height_change h,eq]
  exact phases t r (row_col h.1) 1

theorem col_reflect (o : n%2=1) (l : i<n) :
    cols n i=(↑(n-1):ℝ)-cols n (pre n (back n i)) := by
  rw [col_eq,col_eq,eq_sub_iff_add_eq,←Nat.cast_add,Nat.cast_inj]
  have k : n=2*(n/2)+1 := by omega
  rw [col_value k l,col_value k (both_lt l)]
  unfold pre back;split_ifs <;> omega

theorem reflect_word (h : IsPetalWord p) : Iso (diagram p) (diagram (symWord p)) := by
  unfold diagram;rw [symWord_length]
  split
  · exact reflexive (.join (.join (.join (.line ..) (.line ..)) (.line ..)) (.line ..))
  have t := row_height h.symWord
  rw [symWord_length] at t
  unfold lattice;rw [symWord_length]
  refine reflect (row_col h.1) (row_height h) (row_col h.1) t _ (fun _ => col_reflect h.1) ?_
  intro i l
  rw [height_at (by rwa [symWord_length]),height_at (back_lt l)]
  simp only [symWord,List.getElem_map,List.getElem_reverse,back]
  rw [Nat.cast_sub (by have := level_lt h (back_lt l);unfold back at this;omega)]

end
end HardPetal.Board
