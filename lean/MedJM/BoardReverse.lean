import BoardBack

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

theorem rev_line (c : ℝ) : lineMap (rev c) := by
  apply linear;intros;simp [rev,blend];constructor <;> ring

theorem rev_top (c x a b : ℝ) :
    rev c '' cap x a b=cap (c-x) (c-b) (c-a) := by
  rw [cap,cap,top_symm (c-x)]
  simp only [top,pin,rail,image_union,rev_line c _ _,rev]

theorem rev_flat (c x y a : ℝ) :
    rev c '' flat x y a=flat (c-y) (c-x) (c-a) := by
  rw [flat_symm (c-a) (c-y),flat,flat,rev_line];rfl

variable {n : ℕ} {x y X Y : Labels}

theorem back_le (r : Row n x) (s : Row n y) (t : Row n X) (w : Row n Y)
    (c : ℝ) (e : ∀ j<n, X j=c-x (pre n (back n j)))
    (f : ∀ j<n, Y j=c-y (back n j)) :
    board n X Y ⊆ rev c '' board n x y := by
  intro p hp
  rcases (projection t w).mp hp with ⟨i,h,g⟩|⟨i,h,g⟩
  · obtain ⟨a,b,_⟩ := back_turn s c e f w h
    rw [e _ h,a,b,←rev_top] at g
    obtain ⟨q,u,rfl⟩ := g
    exact ⟨q,(projection r s).mpr (.inl ⟨_,both_lt h,u⟩),rfl⟩
  · have a := (back_turn s c e f w h).2.2
    rw [a,e _ h,f _ h,←rev_flat] at g
    obtain ⟨q,u,rfl⟩ := g
    exact ⟨q,(projection r s).mpr (.inr ⟨_,back_lt h,u⟩),rfl⟩

theorem reflect (r : Row n x) (s : Row n y) (t : Row n X) (w : Row n Y)
    (c : ℝ) (e : ∀ j<n, X j=c-x (pre n (back n j)))
    (f : ∀ j<n, Y j=c-y (back n j)) :
    Iso (board n x y) (board n X Y) := by
  have u := back_le r s t w c e f
  have l := back_le t w r s c (fun i h => by rw [e _ (both_lt h),prior_twice h];ring)
    (fun i h => by rw [f _ (back_lt h),back_twice h];ring)
  have m := Set.image_mono (f:=rev c) l
  have k : (fun p => rev c (rev c p))=id := by funext p;simp [rev]
  rw [image_image,k,image_id] at m
  rw [le_antisymm u m]
  exact rotate180 c (poly_board ..)

end
end HardPetal.Board
