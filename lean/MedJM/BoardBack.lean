import BoardShear

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

def back (n i : ℕ) := n-1-i
def pre (n i : ℕ) := if i=0 then n-1 else i-1

theorem projection {p : V} {n : ℕ} {x y : Labels} (r : Row n x) (s : Row n y) :
    p∈board n x y ↔
    (∃ i<n, p∈cap (x i) (y i) (y (i+1))) ∨
    (∃ i<n, p∈flat (x (pre n i)) (x i) (y i)) := by
  rw [in_board]
  constructor
  · rintro ⟨i,l,h|h⟩
    · exact .inl ⟨i,l,h⟩
    by_cases g : i+1=n
    · rw [g,r.seam,s.seam] at h
      exact .inr ⟨0,by omega,by rwa [show pre n 0=i by simp [pre];omega]⟩
    exact .inr ⟨i+1,by omega,by simpa [pre] using h⟩
  · rintro (⟨i,l,h⟩|⟨i,l,h⟩)
    · exact ⟨_,l,.inl h⟩
    refine ⟨pre n i,by unfold pre;split <;> omega,.inr ?_⟩
    by_cases g : i=0
    · subst i; rwa [show pre n 0+1=n by simp [pre];omega,r.seam,s.seam]
    rwa [show pre n i+1=i by unfold pre;split <;> omega]

variable {n i : ℕ} {x y X Y : Labels}

theorem pre_lt (a : i<n) : pre n i<n := by unfold pre;split <;> omega
theorem back_lt (a : i<n) : back n i<n := by unfold back;omega
theorem both_lt (a : i<n) : pre n (back n i)<n := pre_lt (back_lt a)

theorem back_twice (a : i<n) : back n (back n i)=i := by unfold back;omega
theorem prior_twice (a : i<n) : pre n (back n (pre n (back n i)))=i := by
  unfold pre back;split_ifs <;> omega

theorem back_turn (s : Row n y) (c : ℝ)
    (e : ∀ j<n, X j=c-x (pre n (back n j)))
    (f : ∀ j<n, Y j=c-y (back n j)) (t : Row n Y) (h : i<n) :
    Y (i+1)=c-y (pre n (back n i)) ∧
    Y i=c-y (pre n (back n i)+1) ∧
    X (pre n i)=c-x (back n i) := by
  refine ⟨?_,?_,?_⟩
  · by_cases g : i+1=n
    · rw [g,t.seam,f _ (by omega),show pre n (back n i)=back n 0 by
        unfold pre back;split <;> omega]
    rw [f _ (by omega),show pre n (back n i)=back n (i+1) by unfold pre back;split <;> omega]
  · rw [f i h]
    by_cases g : back n i=0
    · rw [g,show pre n 0+1=n by simp [pre];omega,s.seam]
    rw [show pre n (back n i)+1=back n i by unfold pre;split <;> omega]
  · rw [e _ (pre_lt h)]
    congr 2
    unfold pre back;split_ifs <;> omega

end
end HardPetal.Board
