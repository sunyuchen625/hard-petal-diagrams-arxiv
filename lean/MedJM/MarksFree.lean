import MarksFive

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

theorem flip : twice z b a u v=twice z a b u v := by
  ext p;rw [in_twice,in_twice];exact and_congr_left' ⟨mate_flip,mate_flip⟩
theorem roll : twice z u v a b=twice z a b u v := by ext p;rw [in_twice,in_twice,and_comm]
theorem right : twice z a b v u=twice z a b u v := by
  ext p;rw [in_twice,in_twice];exact and_congr_right' ⟨mate_flip,mate_flip⟩

def five (z a b u v : H m) : Finset (H m) := {z,a,b,u,v}
theorem five_flip : five z b a u v=five z a b u v := by ext;simp [five];tauto
theorem five_roll : five z u v a b=five z a b u v := by ext;simp [five];tauto

theorem pins (z a b u v : H m) : Free (twice z a b u v) (five z a b u v) := by
  have k : ({z,a,b}:Finset (H m))∪{z,u,v}=five z a b u v := by ext;simp [five];tauto
  rw [←k]
  exact (free_sole z a b).keep (reads_pair z u v)

variable (t : Five z a b u v)
include t
theorem Five.count : (five z a b u v).card=5 := by
  simp [five,t.za,t.zb,t.zu,t.zv,t.ab,t.au,t.av,t.bu,t.bv,t.uv]

theorem Five.sum (F : H m → ℝ) :
    (∑ i∈five z a b u v, F i)=F z+(F a+(F b+(F u+F v))) := by
  simp [five,t.za,t.zb,t.zu,t.zv,t.ab,t.au,t.av,t.bu,t.bv,t.uv]

theorem Five.free (h : 20≤m) (k : x∉five z a b u v) :
    freq (twice z a b u v) a x=1/(N m-1) := by
  have n := t.exists h
  have l := row (pins z a b u v) n (x:=a) (by simp [five]) k
  have w := t.right.cross h
  rw [Marks.right (u:=u)] at w
  rw [t.sum,t.count,Nat.cast_ofNat,diagonal,prescribed _ n (z:=z) (b:=b)
    (fun _ e => (in_twice.mp e).1),sym _ a z,t.base h,t.cross h,w] at l
  have d := positive h 1 (by norm_num)
  apply mul_left_cancel₀ (positive h 5 (by norm_num)).ne'
  field_simp at l
  rw [←mul_div_assoc,mul_one,eq_div_iff d.ne']
  linarith

theorem Five.four (h : 20≤m) (k : x∉five z a b u v) :
    freq (twice z a b u v) x a=1/(N m-1) ∧ freq (twice z a b u v) x b=1/(N m-1) ∧
    freq (twice z a b u v) x u=1/(N m-1) ∧ freq (twice z a b u v) x v=1/(N m-1) := by
  have l := t.flip.free h (x:=x) (by rwa [five_flip (a:=a)])
  have g := t.roll.free h (x:=x) (by rwa [five_roll (a:=a) (u:=u)])
  have r := t.roll.flip.free h (x:=x) (by rwa [five_flip (a:=u),five_roll (a:=a) (u:=u)])
  rw [Marks.flip (a:=a)] at l
  rw [Marks.roll (a:=a) (u:=u)] at g
  rw [Marks.flip (a:=u),Marks.roll (a:=a) (u:=u)] at r
  rw [sym _ x a,sym _ x b,sym _ x u,sym _ x v];exact ⟨t.free h k,l,g,r⟩

theorem Five.centre (h : 20≤m) (k : x∉five z a b u v) :
    freq (twice z a b u v) x z=2/(N m-1) := by
  have l := row (pins z a b u v) (t.exists h) (x:=z) (by simp [five]) k
  have r := t.flip.base h
  have g := t.roll.base h
  have w := t.roll.flip.base h
  rw [Marks.flip (a:=a)] at r
  rw [Marks.roll (a:=a) (u:=u)] at g
  rw [Marks.flip (a:=u),Marks.roll (a:=a) (u:=u)] at w
  rw [t.sum,t.count,Nat.cast_ofNat,diagonal,t.base h,r,g,w] at l
  have d := positive h 1 (by norm_num)
  rw [sym _ x z]
  apply mul_left_cancel₀ (positive h 5 (by norm_num)).ne'
  field_simp at l
  rw [←mul_div_assoc,eq_div_iff d.ne']
  linarith

theorem Five.other (h : 20≤m) (k : x∉five z a b u v) (l : y∉five z a b u v) (d : x≠y) :
    (N m-6)*freq (twice z a b u v) x y=2-6/(N m-1) := by
  have r := row (grow (pins z a b u v) x) (t.exists h) (x:=x) (y:=y)
    (by simp) (by simp [l,d.symm])
  obtain ⟨b₁,b₂,b₃,b₄⟩ := t.four h k
  rw [card_insert_of_notMem k,sum_insert k,t.sum,t.count,diagonal,
    t.centre h k,b₁,b₂,b₃,b₄] at r
  norm_num at r
  linear_combination r

theorem Five.missing (h : 20≤m) (k : x∉five z a b u v) (l : y∉five z a b u v) :
    freq (twice z a b u v) z a=2/(N m-1) ∧ freq (twice z a b u v) z b=2/(N m-1) ∧
    freq (twice z a b u v) u x=1/(N m-1) ∧ freq (twice z a b u v) v y=1/(N m-1) := by
  have g := t.flip.base h
  rw [Marks.flip (a:=a)] at g
  rw [sym _ u x,sym _ v y]
  exact ⟨t.base h,g,(t.four h k).2.2.1,(t.four h l).2.2.2⟩

end
end PetalProbability.Marks
