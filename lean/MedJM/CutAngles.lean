import CutRead

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Germs
variable {g : Germs n}

def depart (g : Germs n) (i : ℕ) := proj n (g.out i 0)
def arrive (g : Germs n) (i : ℕ) := proj n (g.out i 1)

theorem depart_eq (g : Germs n) (i : ℕ) :
    g.depart i =
      (g.reach i 0*((fan n).a i-n)*g.d i,g.reach i 0*((fan n).a i-n)) := by
  simp [depart,out,projection,polar,blend,mul_assoc]

theorem arrive_eq (g : Germs n) (i : ℕ) :
    g.arrive i =
      (g.reach i 1*((fan n).b i-n)*g.d (i+1),g.reach i 1*((fan n).b i-n)) := by
  simp [arrive,out,projection,polar,blend,mul_assoc]

theorem a_ne (l : i<2*n+1) : (fan n).a i ≠ n := by
  rcases (show i≤2*n by omega).eq_or_lt with rfl|e
  · rw [(axis_top n).1];linarith
  have g : (fan n).a i=axis n i := by simp [fan,leftX,e.ne]
  rw [g]
  exact fun m => e.ne ((axis_row n).uniq l (by omega : 2*n<2*n+1) (m.trans (middle n).symm))

theorem positive (g : Germs n) (h : 1≤n) (l : i<2*n+1) :
    0<det (g.depart i) (g.arrive i) := by
  have a := mul_pos (g.pos i l 0 (.inl rfl)) (g.pos i l 1 (.inr rfl))
  rw [depart_eq,arrive_eq]
  simp only [det]
  rcases (show i≤2*n by omega).eq_or_lt with rfl|j
  · rw [(axis_top n).1,(axis_top n).2,g.pencil.seam]
    have b := g.pencil.down 0 (2*n) (by omega) le_rfl
    convert mul_pos a (div_pos (sub_pos.mpr b) (by norm_num : (0:ℝ)<4)) using 1
    ring
  have k : (fan n).b i=(fan n).a i := by simp [fan,leftX,rightX,j.ne]
  have q := g.pencil.down i (i+1) (by omega) j
  rw [k]
  convert mul_pos (mul_pos a (sq_pos_of_ne_zero (sub_ne_zero.mpr (a_ne l)))) (sub_pos.mpr q) using 1
  ring

theorem straight (g : Germs n) (h : 1≤n) (l : i<2*n+1) :
    det (g.arrive i) (g.depart ((i+1)%(2*n+1)))=0 ∧
      (g.arrive i).2*(g.depart ((i+1)%(2*n+1))).2<0 := by
  have a := g.pos i l 1 (.inr rfl)
  have x := g.pos _ (Nat.mod_lt (i+1) (by omega : 0<2*n+1)) 0 (.inl rfl)
  rw [arrive_eq,depart_eq]
  have m : (fan n).a ((i+1)%(2*n+1))=(fan n).a (i+1) ∧ g.d ((i+1)%(2*n+1))=g.d (i+1) := by
    rcases (show i+1≤2*n+1 by omega).eq_or_lt with k|k
    · rw [k,Nat.mod_self,seam_a h,g.pencil.seam];exact ⟨rfl,rfl⟩
    rw [Nat.mod_eq_of_lt k];exact ⟨rfl,rfl⟩
  rw [m.1,m.2]
  simp only [det]
  refine ⟨by ring,?_⟩
  rcases alternates h l with ⟨b,c⟩|⟨b,c⟩
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg a (sub_neg.mpr b))
      (mul_pos x (sub_pos.mpr c))
  exact mul_neg_of_pos_of_neg (mul_pos a (sub_pos.mpr c))
    (mul_neg_of_pos_of_neg x (sub_neg.mpr b))

theorem transverse (g : Germs n) (u : i<2*n+1) (v : j<2*n+1) (s : i≠j) :
    det (g.depart i) (g.depart j) ≠ 0 := by
  have t : g.d i≠g.d j := by
    rcases lt_or_gt_of_ne s with a|a
    · exact (g.pencil.down _ _ a (by omega)).ne'
    exact (g.pencil.down _ _ a (by omega)).ne
  rw [depart_eq,depart_eq]
  simp only [det]
  have a := (g.pos i u 0 (.inl rfl)).ne'
  have b := (g.pos j v 0 (.inl rfl)).ne'
  convert mul_ne_zero (mul_ne_zero (mul_ne_zero a (sub_ne_zero.mpr (a_ne u)))
    (mul_ne_zero b (sub_ne_zero.mpr (a_ne v)))) (sub_ne_zero.mpr t) using 1
  ring

end Germs

end
end HardPetal.Petal.Fill.Cut
