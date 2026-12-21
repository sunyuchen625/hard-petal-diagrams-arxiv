import BoardChannel

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {n k i : ℕ} {x X y Y : Labels} {p : V}

def chain (k : ℕ) (x y : Labels) :=
  (⋃ i∈slots k, cap (x i) (y i) (y (i+1))) ∪
  (⋃ i∈slots (k-1), flat (x i) (x (i+1)) (y (i+1)))

theorem poly_chain (k : ℕ) (x y : Labels) : Poly (chain k x y) :=
  .join (Poly.finite (finite_Iio k) (fun _ _ => poly_top ..))
    (Poly.finite (finite_Iio (k-1)) (fun _ _ => .line ..))

theorem chain_def :
    p∈chain k x y ↔
    (∃ i<k, p∈cap (x i) (y i) (y (i+1))) ∨
    ∃ i, i+1<k ∧ p∈flat (x i) (x (i+1)) (y (i+1)) := by
  simp only [chain,slots,mem_union,mem_iUnion,mem_Iio,exists_prop,lt_tsub_iff_right]

theorem chain_eq (a : ∀ i<k, x i=X i) (b : ∀ i≤k, y i=Y i) :
    chain k x y=chain k X Y := by
  ext v
  rw [chain_def,chain_def]
  apply or_congr <;> apply exists_congr <;> intro i <;> apply and_congr_right <;> intro h
  · rw [a _ h,b i (by omega),b (i+1) h]
  · rw [a i (by omega),a _ h,b (i+1) (by omega)]

theorem link_up (k : ℕ) (l : 0<k) (x y : Labels) :
    chain (k+1) x y=chain k x y ∪ cap (x k) (y k) (y (k+1)) ∪
      flat (x (k-1)) (x k) (y k) := by
  ext p
  simp only [chain_def,mem_union]
  constructor
  · rintro (⟨i,h,m⟩|⟨i,h,m⟩)
    · rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl|e
      · exact .inl (.inr m)
      exact .inl (.inl (.inl ⟨_,e,m⟩))
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with e|e
    · rw [show k-1=i by omega,←e];exact .inr m
    exact .inl (.inl (.inr ⟨_,e,m⟩))
  · rintro (((⟨i,h,m⟩|⟨i,h,m⟩)|m)|m)
    · exact .inl ⟨i,by omega,m⟩
    · exact .inr ⟨i,by omega,m⟩
    · exact .inl ⟨k,by omega,m⟩
    · exact .inr ⟨k-1,by omega,by rwa [show k-1+1=k by omega]⟩

theorem cut (r : Row (k+1) x) (s : Row (k+1) y) :
    board (k+1) x y = chain (k+1) x y ∪ flat (x k) (x 0) (y 0) := by
  ext p
  rw [in_board,mem_union,chain_def]
  constructor
  · rintro ⟨i,l,m|m⟩
    · exact .inl (.inl ⟨_,l,m⟩)
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|e
    · exact .inr (by rwa [r.seam,s.seam] at m)
    exact .inl (.inr ⟨i,by omega,m⟩)
  · rintro ((⟨i,l,m⟩|⟨i,l,m⟩)|m)
    · exact ⟨i,l,.inl m⟩
    · exact ⟨i,by omega,.inr m⟩
    · exact ⟨k,by omega,.inr (by rwa [r.seam,s.seam])⟩

theorem leave (l : 0<k) (r : Row (k+1) x) (s : Row (k+1) y) :
    board (k+1) x y = chain k x y ∪ arch (x (k-1)) (x 0) (y k) (y 0) (x k) := by
  rw [cut r s,link_up _ l,s.seam,flat_symm (y 0)]
  unfold arch arms
  ac_rfl

end
end HardPetal.Board
