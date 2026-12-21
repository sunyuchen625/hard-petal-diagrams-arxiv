import BoardReplace

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {k : ℕ} {x y : Labels}

theorem cap_turn (x a b : ℝ) : cap x a b=cap x b a := top_symm ..

theorem triple_cut (p : Row (k+3) x) (q : Row (k+3) y) (h : 0<k) :
    board (k+3) x y =
    (chain k x y∪legs (x (k-1)) (x 0) (y k) (y 0) (x k) (x (k+2))) ∪
      joint (x k) (x (k+2)) (y k) (y 0) (y (k+1)) (y (k+2)) (x (k+1)) := by
  rw [cut p q,link_up (k+2) (by omega),link_up (k+1) (by omega),link_up k h,
    show k+2-1=k+1 by omega,show k+1-1=k by omega,q.seam,
    cap_turn (x (k+2)),flat_symm (y 0) (x (k+2)),flat_symm (y (k+2)) (x (k+1))]
  unfold legs joint arch arms cap
  ac_rfl

theorem third_cut (p : Row 3 x) (q : Row 3 y) :
    board 3 x y = flat (x 0) (x 2) (y 0)∪
      joint (x 0) (x 2) (y 0) (y 0) (y 1) (y 2) (x 1) := by
  have l : chain 1 x y=cap (x 0) (y 0) (y 1) := by
    ext w
    simp [chain_def]
  rw [cut p q,link_up 2 (by decide),link_up 1 (by decide),l,q.seam,
    cap_turn (x 2),show 2-1=(1:ℕ) by decide,flat_symm (y 0) (x 2),flat_symm (y 2) (x 1)]
  norm_num only [Nat.sub_self]
  unfold joint arch arms cap
  ac_rfl

theorem plate_one : Iso (plate 1 2 0) (plate 0 1 0) := by
  have p : Poly (plate 1 2 0) := .join (.join (.join (.line ..) (.line ..)) (.line ..)) (.line ..)
  have d : shift 0 (-1) '' plate 1 2 0=plate 0 1 0 := by
    simp only [plate,pin,flat,image_union,shift_linear 0 (-1) _ _]
    norm_num [shift]
  simpa only [d] using translateX 0 (-1) p

theorem clear_chain {u v m n : ℝ} (l : u<v)
    (e : m≠n) (g : ∀ t≤k, ¬span m n (y t))
    (f : ∀ t<k, ¬span u v (x t)) : Window (chain k x y) u v (y k) (y 0) m n := by
  refine ⟨poly_chain ..,l,e,g k le_rfl,g 0 (by omega),fun _ _ _ => under,?_,?_⟩
  · intro i j z t b
    rcases over t with ⟨d,c,rfl⟩|⟨a,_⟩
    · exact (f _ c b).elim
    exact a
  · intro i j t
    obtain ⟨d,c,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl,_⟩⟩ := endpoint t <;> exact g _ (by omega)

end
end HardPetal.Board
