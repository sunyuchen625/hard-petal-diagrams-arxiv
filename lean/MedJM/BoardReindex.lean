import BoardRemainder

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {n i j k : ℕ} {x X y Y : Labels}

def spin (n : ℕ) (x : Labels) (k i : ℕ) := x ((i+k)%n)

theorem index (u : i<n) (v : j<n) (g : (i+k)%n=(j+k)%n) : i=j := by
  have t : i+k ≡ j+k [MOD n] := g
  exact (Nat.ModEq.add_right_cancel' k t).eq_of_lt_of_lt u v

theorem Row.spin_row (r : Row n x) (k : ℕ) : Row n (spin n x k) := by
  refine ⟨by simp [spin],?_⟩
  intro i j a b h
  exact index (k:=k) a b (r.uniq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h)

theorem Row.closed (r : Row n x) (i : ℕ) (h : i≤n) : x (i%n)=x i := by
  rcases h.eq_or_lt with rfl|u
  · rw [Nat.mod_self,r.seam]
  rw [Nat.mod_eq_of_lt u]

theorem Row.advance (r : Row n x) (h : 0<n) (k i : ℕ) :
    spin n x k (i+1) = x ((i+k)%n+1) := by
  unfold spin
  rw [←r.closed ((i+k)%n+1) (Nat.mod_lt _ h),Nat.mod_add_mod,
    show i+1+k=i+k+1 by omega]

theorem spin_cell (r : Row n x) (s : Row n y) (h : 0<n) (k i : ℕ) :
    cell (spin n x k) (spin n y k) i 1 = cell x y ((i+k)%n) 1 := by
  rw [cell,r.advance h,s.advance h]
  rfl

theorem rotate (r : Row n x) (s : Row n y) (k : ℕ) :
    board n (spin n x k) (spin n y k)=board n x y := by
  ext p
  rw [in_board,in_board]
  constructor
  · rintro ⟨i,l,t⟩
    rw [spin_cell r s (by omega)] at t
    exact ⟨_,Nat.mod_lt _ (by omega),t⟩
  rintro ⟨j,l,t⟩
  refine ⟨(j+(n-k%n))%n,Nat.mod_lt _ (by omega),?_⟩
  have e : ((j+(n-k%n))%n+k)%n=j := by
    rw [Nat.mod_add_mod,←Nat.add_mod_mod _ k,show j+(n-k%n)+k%n=j+n by
      have := Nat.mod_lt k (show 0<n by omega);omega,Nat.add_mod_right,Nat.mod_eq_of_lt l]
  rwa [spin_cell r s (by omega),e]

theorem congr_board (r : Row n x) (s : Row n y) (t : Row n X) (w : Row n Y)
    (e : ∀ i<n, x i=X i) (g : ∀ i<n, y i=Y i) :
    board n x y=board n X Y := by
  ext p
  rw [in_board,in_board]
  apply exists_congr
  intro i;apply and_congr_right
  intro l
  obtain ⟨j,u,f⟩ := next l
  simp only [cell,e i l,g i l,f _ r,f _ t,f _ s,f _ w,e j u,g j u]

end
end HardPetal.Board
