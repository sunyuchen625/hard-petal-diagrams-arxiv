import CapOrder

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {d e : Labels} {u v x z : ℝ}

def crest (n : ℕ) (d : Labels) (t : ℝ) :=
  blend t (-(1:ℝ)/2*d (2*n)) (1/2*d 0)

theorem Pencil.high (p : Pencil n d) (a : i<2*n) (b : t∈Icc (0:ℝ) 1)
    (c : u∈Ioo (0:ℝ) 1) :
    (u-1/2)*betweenSlopes d i t<crest n d u := by
  have l := (p.le a le_rfl).trans (p.bounds a b).1
  have g := (p.bounds a b).2.trans (p.le (Nat.zero_le _) a.le)
  have s := p.down 0 (2*n) (by omega) le_rfl
  unfold crest blend
  rcases l.eq_or_lt with h|h
  · rw [h]
    linarith [mul_pos c.1 (sub_pos.mpr (show betweenSlopes d i t<d 0 by linarith))]
  linarith [mul_pos (sub_pos.mpr c.2) (sub_pos.mpr h),
    mul_nonneg c.1.le (sub_nonneg.mpr g)]

/-- The first alternative includes every spoke and all but one rim.
Only the last rim passes from one side of the center to the other. -/
def relation (n : ℕ) (d e : Labels) (x z v : ℝ) :=
  (∃ i<2*n, ∃ t∈Icc (0:ℝ) 1, z=(x-n)*betweenSlopes d i t ∧ v=(x-n)*betweenSlopes e i t) ∨
  ∃ t∈Ioo (0:ℝ) 1, x-n=t-1/2 ∧ z=crest n d t ∧ v=crest n e t

theorem relation_le (p : Pencil n d) (q : Pencil n e)
    {a b : ℝ} (l : relation n d e x z v) (k : relation n d e x a b) :
    z≤a ↔ v≤b := by
  rcases l with ⟨i,h,t,r,rfl,rfl⟩|⟨t,r,f,rfl,rfl⟩ <;>
    rcases k with ⟨j,g,u,s,rfl,rfl⟩|⟨u,s,w,rfl,rfl⟩
  · rcases lt_trichotomy 0 (x-n) with c|c|c
    · rw [mul_le_mul_iff_right₀ c,mul_le_mul_iff_right₀ c,p.order g h s r,q.order g h s r]
    · simp [←c]
    have flip (a b : ℝ) : (x-n)*a≤(x-n)*b ↔ b≤a := by
      conv_rhs => rw [←mul_le_mul_iff_right₀ (neg_pos.mpr c),neg_mul,neg_mul,neg_le_neg_iff]
    rw [flip,flip,
      p.order h g r s,q.order h g r s]
  · rw [w];exact iff_of_true (p.high h r s).le (q.high h r s).le
  · rw [f];exact iff_of_false (not_le_of_gt (p.high g s r)) (not_le_of_gt (q.high g s r))
  simp [show t=u by linarith]

theorem relation_safe (p : Pencil n d) (q : Pencil n e) :
    Warp.Safe (fun x _ z v => relation n d e x z v) := by
  intro x _ z v a b l k
  exact ⟨(relation_le p q l k).mp,fun h => lt_of_not_ge fun f =>
    (not_le_of_gt h) ((relation_le p q k l).mpr f)⟩

end
end HardPetal.Petal.Fill
