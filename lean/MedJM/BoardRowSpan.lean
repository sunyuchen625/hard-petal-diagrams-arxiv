import BoardIncidence

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open Sign (Joins Good Inside Outside)
variable {p q : Word} {m w i j a b c d k t n : ℕ}

theorem pair_range (o : n%2=1) (l : i+1<n) (r : j+1<n)
    (a : i%2=1) (b : j%2=1) (e : hit i k) :
    let X := swapped n i j
    min (X k) (X (k+1)) = (↑((k+1)/2):ℝ) ∧
    max (X k) (X (k+1)) = (↑(n/2+1+j/2):ℝ) := by
  have h : n=2*(n/2)+1 := by omega
  unfold hit at e
  have p : k+1<n := by omega
  dsimp only
  rw [swapped_eq (by omega),swapped_eq p,col_eq,col_eq,
    col_value h (ex_lt (by omega) (by omega) (by omega)),
    col_value h (ex_lt (by omega) (by omega) p)]
  rcases e with c|c
  · rw [c,show ex i j i=j by simp [ex],show ex i j k=k by unfold ex;split_ifs <;> omega]
    rw [ite_eq_left (show k%2=0 by omega),ite_eq_right (show j%2≠0 by omega)]
    have z : (↑(k/2):ℝ)≤↑(n/2+1+j/2) := by exact_mod_cast (by omega : k/2≤n/2+1+j/2)
    rw [min_eq_left z,max_eq_right z,show k/2=i/2 by omega];exact ⟨rfl,rfl⟩
  subst k
  rw [show ex i j i=j by simp [ex],show ex i j (i+1)=i+1 by unfold ex;split_ifs <;> omega]
  rw [ite_eq_left (show (i+1)%2=0 by omega),ite_eq_right (show j%2≠0 by omega)]
  have z : (↑((i+1)/2):ℝ)≤↑(n/2+1+j/2) := by exact_mod_cast
    (by omega : (i+1)/2≤n/2+1+j/2)
  rw [min_eq_right z,max_eq_left z];exact ⟨rfl,rfl⟩

theorem ordered (e : i<j) (g : Spot p i) (h : Spot p j)
    (k₀ : hit i k) (t₀ : hit j t) (f : mates m w (following p k) (following p t))
    (no : ¬touch p m w i j) :
    (k+1)/2<(t+1)/2 ∧ i/2<j/2 := by
  unfold hit at k₀ t₀
  unfold Spot at g h
  by_contra a
  have j' : i+2=j := by omega
  have r : k=i := by omega
  have s : t+1=j := by omega
  have v : j<p.length := by omega
  unfold following at f
  rw [r,s,Nat.mod_eq_of_lt g.1,Nat.mod_eq_of_lt v] at f
  exact no ⟨j',f⟩

theorem nested (o : p.length%2=1) (e : i≠j) (g : Spot p i) (h : Spot p j)
    (k₀ : hit i k) (t₀ : hit j t) (f : mates m w (following p k) (following p t))
    (no : ¬touch p m w i j) (back : ¬touch p m w j i) :
    let X := swapped p.length i j
    separate (X k) (X (k+1)) (X t) (X (t+1)) := by
  obtain ⟨k₁,k₂⟩ := pair_range o g.1 h.1 g.2 h.2 k₀
  have a := pair_range o h.1 g.1 h.2 g.2 t₀
  dsimp only at a
  rw [swapped_symm _ i j] at a
  obtain ⟨t₁,t₂⟩ := a
  dsimp only;unfold separate outside
  rw [k₁,k₂,t₁,t₂]
  simp only [Nat.cast_lt]
  rcases e.lt_or_gt with d|d
  · have := ordered d g h k₀ t₀ f no
    omega
  have := ordered d h g t₀ k₀ f.symm back
  omega

end
end HardPetal.Board
