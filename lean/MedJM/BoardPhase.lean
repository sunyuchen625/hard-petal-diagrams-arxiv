import BoardReverse

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

def phase (n : ℕ) (f : ℕ → ℕ) (k i : ℕ) := (↑((f i+k)%n) : ℝ)
variable {n k : ℕ} {x X y : Labels} {f : ℕ → ℕ}

theorem phase_eq (i : ℕ) :
    phase n f k i=↑((f i%n+k)%n) := by rw [phase,Nat.mod_add_mod]

theorem phase_row (r : Row n (phase n f 0)) (k : ℕ) : Row n (phase n f k) := by
  have eq (i j : ℕ) : phase n f 0 i=phase n f 0 j ↔ phase n f k i=phase n f k j := by
    simp only [phase,Nat.cast_inj,Nat.add_zero]
    exact ⟨fun h => (Nat.ModEq.add_right k h : f i+k ≡ f j+k [MOD n]),
      fun h => Nat.ModEq.add_right_cancel' k h⟩
  exact ⟨(eq ..).mp r.seam,fun a b e => r.uniq a b ((eq ..).mpr e)⟩

theorem next_phase (l : 2≤n) (r : Row n (phase n f 0)) (s : Row n y) (k : ℕ) :
    Iso (board n (phase n f k) y) (board n (phase n f (k+1)) y) := by
  let top := fun i => (f i+k)%n+1=n
  have step (i) (h : ¬top i) : phase n f (k+1) i=phase n f k i+1 := by
    have b := Nat.mod_lt (f i+k) (show 0<n by omega)
    unfold top at h
    rw [phase,phase,←Nat.add_assoc,←Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : (f i+k)%n+1<n)]
    push_cast;rfl
  have t := phase_row r k
  have u := phase_row r (k+1)
  by_cases e : ∃ j<n, top j
  · obtain ⟨j,m,q⟩ := e
    have d (i) (h : i<n) (ne : i≠j) : phase n f k i<phase n f k j := by
      have b := Nat.mod_lt (f i+k) (show 0<n by omega)
      have x : phase n f k i≠phase n f k j := fun w => ne (t.uniq h m w)
      unfold top at q
      simp only [phase,Nat.cast_lt,ne_eq,Nat.cast_inj] at x ⊢
      omega
    have a (i) (h : i<n) (ne : i≠j) : ¬top i := by
      have b := d i h ne
      simp only [phase,Nat.cast_lt] at b
      unfold top at q ⊢;omega
    refine origin l t u s j m d ?_ ?_ (-1) ?_
    · intro i h ne
      rw [step _ (a _ h ne),phase,←Nat.add_assoc,←Nat.mod_add_mod,
        show (f j+k)%n+1=n from q,Nat.mod_self,Nat.cast_zero]
      unfold phase;positivity
    · intro i h ne v b nv g
      rw [step _ (a _ h ne),step _ (a _ b nv)];linarith
    · intro i _
      exact lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _)
  refine relabel t u s ?_
  intro i h j m g
  rw [step _ (fun z => e ⟨i,h,z⟩),step _ (fun z => e ⟨j,m,z⟩)];linarith

theorem phases (l : 2≤n) (r : Row n (phase n f 0)) (s : Row n y) (k : ℕ) :
    Iso (board n (phase n f 0) y) (board n (phase n f k) y) := by
  induction k with
  | zero => exact reflexive (poly_board ..)
  | succ k ih => exact ih.trans (next_phase l r s k)

end
end HardPetal.Board
