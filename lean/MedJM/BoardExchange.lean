import BoardPass

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {n i : ℕ} {x y X : Labels} {a b c f r s : ℝ}
def levels (y : Labels) (i : ℕ) := depth (y i) (y (i+1))

theorem move_cap (p : Row n x) (q : Row n X) (u : Row n y) (l : i<n)
    (t : crown (y i) (y (i+1)) (levels y i) r s) :
    move n x X y r s (x i) (X i) := by
  rcases t.1.eq_or_lt with e|e
  · refine .inl ⟨e.symm,?_⟩
    rcases t.2.2.2 with w|w|w
    · obtain ⟨j,m,k⟩ := pred l
      exact ⟨j,m,w.trans (k _ u).symm,1,by simp [blend,k _ p],by simp [blend,k _ q]⟩
    · exact ⟨i,l,w,0,by simp [blend],by simp [blend]⟩
    · exact (depth_pos (y i) (y (i+1))).ne (e.trans w) |>.elim
  exact .inr ⟨e,i,l,rfl,rfl,t⟩

theorem move_cell (p : Row n x) (q : Row n X) (u : Row n y) (l : i<n) :
    Wires .X (move n x X y) (cell x y i (levels y i)) (cell X y i (levels y i)) := by
  have k : 0≤levels y i := (depth_pos ..).le
  have post (a : ℝ) (a0 : a=y i ∨ a=y (i+1)) :
      Wires .X (move n x X y) (pin (x i) a (levels y i)) (pin (X i) a (levels y i)) := by
    apply Wires.X
    intro t s r
    simp only [stay]
    exact move_cap p q u l ⟨lo k s,hi k r,by
      rcases a0 with rfl|rfl
      · exact ⟨min_le_left ..,le_max_left ..⟩
      · exact ⟨min_le_right ..,le_max_right ..⟩,by tauto⟩
  refine .join (.join (.join (post _ (.inl rfl)) (.X ?_)) (post _ (.inr rfl))) (.X ?_)
  · intro t s r
    simp only [stay]
    exact move_cap p q u l ⟨k,le_rfl,between s r _ _,by tauto⟩
  · intro t _ _
    simp only [stay]
    exact .inl ⟨rfl,i,l,rfl,t,rfl,rfl⟩

/-- Noninterleaving column exchanges by an ambient PL motion.
An arbitrary permutation of columns is allowed if every inversion
has strictly disjoint or strictly nested endpoints. -/
theorem exchange (p : Row n x) (q : Row n X) (u : Row n y) (g : Pass n x X y) :
    Iso (board n x y) (board n X y) := by
  have e : ∀ i<n, 0<levels y i := fun _ _ => depth_pos ..
  refine (deepen p e y).trans (Iso.trans ?_ (deepen q e y).symm)
  exact (Wires.finite (Set.finite_Iio n) (fun i t => move_cell p q u t)).iso
    (g.move_safe p q u)

theorem relabel (p : Row n x) (q : Row n X) (u : Row n y)
    (mono : ∀ i<n, ∀ j<n, x i<x j → X i<X j) :
    Iso (board n x y) (board n X y) :=
  exchange p q u (fun i l j m e v => (not_lt.mpr (mono i l j m e).le v).elim)

end
end HardPetal.Board
