import BoardPositions

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open Sign (Joins Good Inside Outside)
variable {p q : Word} {m w i j a b c d k t n : ℕ}

def featured (m w a b : ℕ) := Joins a b m (w+1) ∨ Joins a b (m+1) w

theorem Positions.swap (e : Positions p m w i j) (v : IsPetalWord (p.map (swapMW m w))) :
    Positions (p.map (swapMW m w)) m w j i := by
  have r := e.right.1
  have l := e.left.1
  have h := e.gap
  have A := (swapMW_eval_lt m w m h).1 rfl
  have B := (swapMW_eval_lt m w (m+1) h).2.1 rfl
  have C := (swapMW_eval_lt m w w h).2.2.1 rfl
  have D := (swapMW_eval_lt m w (w+1) h).2.2.2.1 rfl
  refine ⟨v,h,by simpa using e.lim,by simpa [Spot] using e.right,by simpa [Spot] using e.left,
    ?_,?_,?_⟩
  · rw [mapped (by omega),mapped r]
    rcases e.inner with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> simp [Joins,B,C]
  · rw [mapped (by omega),mapped l]
    rcases e.outer with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> simp [Joins,A,D]
  · intro k t
    have f : Spot p k := by simpa [Spot] using t
    rw [mapped (by have := f.1;omega),mapped f.1]
    exact (e.all k f).swapped h

theorem apart (h : IsPetalWord p) (u : Spot p i) (v : Spot p j) (ne : i≠j) :
    p[i]!≠p[j]! ∧ p[i]!≠p[j+1]! ∧ p[i+1]!≠p[j]! ∧ p[i+1]!≠p[j+1]! := by
  unfold Spot at *
  have k (r s : ℕ) (a : r<p.length) (b : s<p.length) (e : r≠s) : p[r]!≠p[s]! :=
    fun g => e ((Referee.indexUnique h a b).mp g)
  exact ⟨k i j (by omega) (by omega) ne,k i (j+1) (by omega) v.1 (by omega),
    k (i+1) j u.1 (by omega) (by omega),k _ _ u.1 v.1 (by omega)⟩

theorem distinct (g : m+2≤w) (u : featured m w a b) (v : Good m w c d)
    (h : a≠c ∧ a≠d ∧ b≠c ∧ b≠d) : separate a b c d := by
  simp only [featured,Sign.Good,Joins,Inside,Outside] at u v
  rcases le_total a b with l|l <;> rcases le_total c d with k|k
  all_goals
    unfold separate outside
    rw [show min (a:ℝ) b=↑(min a b) by exact_mod_cast rfl,
      show max (a:ℝ) b=↑(max a b) by exact_mod_cast rfl,
      show min (c:ℝ) d=↑(min c d) by exact_mod_cast rfl,
      show max (c:ℝ) d=↑(max c d) by exact_mod_cast rfl]
    simp only [Nat.cast_lt,min_eq_left,min_eq_right,max_eq_left,max_eq_right,l,k]
    omega

theorem separate.symm {a b c d : ℝ} (e : separate a b c d) : separate c d a b := Or.symm e

theorem featured_separate (e : Positions p m w i j) (l : Spot p k) (r : Spot p t)
    (s : k≠t) (f : k=i ∨ k=j) :
    separate (heights p k) (heights p (k+1)) (heights p t) (heights p (t+1)) := by
  have a : featured m w p[k]! p[k+1]! := by
    rcases f with rfl|rfl
    · exact .inl e.outer
    exact .inr e.inner
  have g := distinct e.gap a (e.all _ r) (apart e.valid l r s)
  simp only [heights,Nat.mod_eq_of_lt l.1,Nat.mod_eq_of_lt r.1,
    Nat.mod_eq_of_lt (by have := l.1;omega : k<p.length),
    Nat.mod_eq_of_lt (by have := r.1;omega : t<p.length)]
  exact g

end
end HardPetal.Board
