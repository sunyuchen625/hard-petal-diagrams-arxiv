import BoardCrossCols

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open Sign (Joins Good Inside Outside)
variable {p q : Word} {m w i j a b c d k t n : ℕ}

def hit (i k : ℕ) := k+1=i ∨ k=i
def mates (m w a b : ℕ) := Joins a b m (m+1) ∨ Joins a b w (w+1)
def touch (p : Word) (m w i j : ℕ) := i+2=j ∧ mates m w p[i+1]! p[j]!

theorem inversion (e : m+2≤w) (l : a<b) (h : swapMW m w b < swapMW m w a) :
    mates m w a b := by
  unfold swapMW at h
  unfold mates Joins;split_ifs at h <;> omega

theorem mates.symm (e : mates m w a b) : mates m w b a := by
  have h {i j : ℕ} (e : Joins a b i j) : Joins b a i j := e.elim
    (fun g => .inr g.symm) (fun g => .inl g.symm)
  exact Or.imp h h e

def following (p : Word) (k : ℕ) := p[(k+1)%p.length]!

theorem dual_height (p : Word) (k : ℕ) :
    spin p.length (heights p) 1 k=(following p k:ℝ) := by
  simp [spin,heights,following]

theorem dual_change (h : IsPetalWord p) (m w k : ℕ) :
    spin p.length (heights (p.map (swapMW m w))) 1 k=(swapMW m w (following p k):ℝ) := by
  simp only [spin,heights,List.length_map,Nat.mod_mod,following]
  rw [mapped (Nat.mod_lt _ h.2.1)]

theorem find_hit (h : IsPetalWord p) (z : Spot p i) (a : k<p.length)
    (g : following p k=p[i]! ∨ following p k=p[i+1]!) : hit i k := by
  have u := z.1
  have r := z.2
  by_cases t : k+1=p.length
  · unfold following at g
    rw [t,Nat.mod_self] at g
    rcases g with g|g
    · have := (Referee.indexUnique h (by omega) (by omega)).mp g;omega
    · have := (Referee.indexUnique h (by omega) u).mp g;omega
  unfold following at g
  rw [Nat.mod_eq_of_lt (by omega : k+1<p.length)] at g
  unfold hit
  rcases g with g|g
  · have := (Referee.indexUnique h (by omega) (by omega)).mp g;omega
  · have := (Referee.indexUnique h (by omega) u).mp g;omega

theorem Positions.locate_rows (e : Positions p m w i j) (l : k<p.length) (r : t<p.length)
    (v : mates m w (following p k) (following p t)) :
    hit i k ∧ hit j t ∨ hit i t ∧ hit j k := by
  have a := e.outer
  have b := e.inner
  have u := find_hit e.valid e.left l
  have h := find_hit e.valid e.left r
  have d := find_hit e.valid e.right l
  have w' := find_hit e.valid e.right r
  unfold mates Joins at v
  unfold Joins at a b
  rcases v with (v|v)|(v|v)
  · exact .inl ⟨u (by grind),w' (by grind)⟩
  · exact .inr ⟨h (by grind),d (by grind)⟩
  · exact .inr ⟨h (by grind),d (by grind)⟩
  · exact .inl ⟨u (by grind),w' (by grind)⟩

end
end HardPetal.Board
