import CapReading

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {K : Set V}

def Picture.depart (p : Picture n K) (i : ℕ) :=
  view (p.frame.apply (L n p.d p.paint i))-p.center
def Picture.arrive (p : Picture n K) (i : ℕ) :=
  view (p.frame.apply (R n p.d p.paint i))-p.center

theorem Picture.depart_eq (p : Picture n K) (i : ℕ) :
    p.depart i=(p.frame.scale*((fan n).a i-n)*p.d i, p.frame.scale*((fan n).a i-n)) := by
  ext <;> simp [depart,view,L,Frame.apply,center] <;> ring

theorem Picture.arrive_eq (p : Picture n K) (i : ℕ) :
    p.arrive i=(p.frame.scale*((fan n).b i-n)*p.d (i+1), p.frame.scale*((fan n).b i-n)) := by
  ext <;> simp [arrive,view,R,Frame.apply,center] <;> ring

theorem Picture.positive (p : Picture n K) (h : 1≤n) (l : i<2*n+1) :
    0<det (p.depart i) (p.arrive i) := by
  have a := p.frame.pos
  rw [p.arrive_eq,p.depart_eq]
  simp only [det]
  rcases (show i≤2*n by omega).eq_or_lt with rfl|j
  · rw [(axis_top n).1,(axis_top n).2,p.pencil.seam]
    have b := p.pencil.down 0 (2*n) (by omega) le_rfl
    convert mul_pos (sq_pos_of_pos a) (div_pos (sub_pos.mpr b) (by norm_num : (0:ℝ)<4)) using 1
    ring
  have k : (fan n).b i=(fan n).a i := by simp [fan,leftX,rightX,j.ne]
  have c : (fan n).a i ≠ n := by
    have e : (fan n).a i=axis n i := by simp [fan,leftX,j.ne]
    rw [e]
    exact fun m => j.ne ((axis_row n).uniq l (by omega : 2*n<2*n+1) (m.trans (middle n).symm))
  have q := p.pencil.down i (i+1) (by omega) j
  rw [k]
  convert mul_pos (sq_pos_of_ne_zero (mul_ne_zero a.ne' (sub_ne_zero.mpr c)))
    (sub_pos.mpr q) using 1
  ring

theorem Picture.straight (p : Picture n K) (h : 1≤n) (l : i<2*n+1) :
    det (p.arrive i) (p.depart ((i+1)%(2*n+1)))=0 ∧
      (p.arrive i).2*(p.depart ((i+1)%(2*n+1))).2<0 := by
  have a := p.frame.pos
  rw [p.arrive_eq,p.depart_eq]
  have m : (fan n).a ((i+1)%(2*n+1))=(fan n).a (i+1) ∧ p.d ((i+1)%(2*n+1))=p.d (i+1) := by
    rcases (show i+1≤2*n+1 by omega).eq_or_lt with k|k
    · rw [k,Nat.mod_self,seam_a h,p.pencil.seam];exact ⟨rfl,rfl⟩
    rw [Nat.mod_eq_of_lt k];exact ⟨rfl,rfl⟩
  rw [m.1,m.2]
  simp only [det]
  refine ⟨by ring,?_⟩
  rcases alternates h l with ⟨b,c⟩|⟨b,c⟩
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg a (sub_neg.mpr b))
      (mul_pos a (sub_pos.mpr c))
  exact mul_neg_of_pos_of_neg (mul_pos a (sub_pos.mpr c))
    (mul_neg_of_pos_of_neg a (sub_neg.mpr b))

theorem Picture.transverse (p : Picture n K) (i j : ℕ)
    (u : i<2*n+1) (v : j<2*n+1) (s : i≠j) :
    det (p.depart i) (p.depart j) ≠ 0 := by
  have h : 1≤n := by omega
  have l {k : ℕ} (a : k<2*n+1) : (fan n).a k ≠ n := by
    rcases (show k≤2*n by omega).eq_or_lt with rfl|e
    · rw [(axis_top n).1];linarith
    have g : (fan n).a k=axis n k := by simp [fan,leftX,e.ne]
    rw [g]
    exact fun m => e.ne ((axis_row n).uniq a (by omega : 2*n<2*n+1) (m.trans (middle n).symm))
  have t : p.d i≠p.d j := by
    rcases lt_or_gt_of_ne s with a|a
    · exact (p.pencil.down _ _ a (by omega)).ne'
    exact (p.pencil.down _ _ a (by omega)).ne
  rw [p.depart_eq,p.depart_eq]
  simp only [det]
  have b := p.frame.pos.ne'
  convert mul_ne_zero (mul_ne_zero (mul_ne_zero b (sub_ne_zero.mpr (l u)))
    (mul_ne_zero b (sub_ne_zero.mpr (l v)))) (sub_ne_zero.mpr t) using 1
  ring

end
end HardPetal.Petal.Fill
