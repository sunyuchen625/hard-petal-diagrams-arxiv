import BoardReindex

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {n k j i : ℕ} {x X y : Labels}

theorem last_to_first (l : 0<k) (r : Row (k+1) x) (s : Row (k+1) X) (t : Row (k+1) y)
    (a : ∀ i<k, x i<x k) (b : ∀ i<k, X k<X i)
    (c : ∀ i<k, ∀ j<k, x i<x j → X i<X j)
    (z : ℝ) (d : ∀ i<k, z<x i) :
    Iso (board (k+1) x y) (board (k+1) X y) := by
  let w := fun i => if i=k then z else x i
  have f (i) (h : i<k) : w i=x i := ite_eq_right h.ne
  have m : w k=z := ite_eq_left rfl
  have u : Row (k+1) w := by
    refine ⟨?_,?_⟩
    · rw [f _ l,show w (k+1)=x (k+1) from ite_eq_right (by omega),r.seam]
    intro i j g h e
    rcases (Nat.lt_succ_iff.mp g).eq_or_lt with rfl|h₁ <;>
      rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl|h₂
    · rfl
    · rw [m,f _ h₂] at e;exact ((d _ h₂).ne e).elim
    · rw [m,f _ h₁] at e;exact ((d _ h₁).ne' e).elim
    rw [f _ h₁,f _ h₂] at e
    exact r.uniq g h e
  have left : outer k w := .inr (fun i h => by rw [m,f i h];exact d _ h)
  refine (recast l r u t (.inl a) left (fun _ h => (f _ h).symm)).trans (relabel u s t ?_)
  intro i g j h e
  rcases (Nat.lt_succ_iff.mp g).eq_or_lt with rfl|h₁ <;>
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl|h₂
  · exact e.false.elim
  · exact b _ h₂
  · rw [m,f _ h₁] at e; exact (not_le.mpr (d _ h₁) e.le).elim
  rw [f _ h₁,f _ h₂] at e
  exact c _ h₁ _ h₂ e

theorem origin (l : 2≤n) (r : Row n x) (s : Row n X) (t : Row n y) (j : ℕ) (m : j<n)
    (a : ∀ i<n, i≠j → x i<x j) (b : ∀ i<n, i≠j → X j<X i)
    (c : ∀ i<n, i≠j → ∀ h<n, h≠j → x i<x h → X i<X h)
    (z : ℝ) (d : ∀ i<n, z<x i) :
    Iso (board n x y) (board n X y) := by
  cases n with
  | zero => omega
  | succ k =>
    have e : (k+(j+1))%(k+1)=j := by
      rw [show k+(j+1)=j+(k+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt m]
    have u (i : ℕ) (h : i<k) : (i+(j+1))%(k+1) ≠ j := by
      intro w;have := index (by omega : i<k+1) (by omega : k<k+1) (w.trans e.symm)
      omega
    rw [←rotate r t (j+1),←rotate s t (j+1)]
    refine last_to_first (by omega) (r.spin_row _) (s.spin_row _) (t.spin_row _) ?_ ?_ ?_ z ?_
    · intro i h; simp only [spin,e];exact a _ (Nat.mod_lt _ (by omega)) (u i h)
    · intro i h; simp only [spin,e];exact b _ (Nat.mod_lt _ (by omega)) (u i h)
    · exact fun i h v g => c _ (Nat.mod_lt _ (by omega)) (u _ h) _ (Nat.mod_lt _ (by omega)) (u _ g)
    · exact fun _ _ => d _ (Nat.mod_lt _ (by omega))

end
end HardPetal.Board
