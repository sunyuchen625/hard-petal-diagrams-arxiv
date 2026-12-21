import BoardClearance

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {A : Set V} {u v a b m n x y z w t h : ℝ}

def ramp (u a m : ℝ) := arc (u,a,0) (u,m,1)
def canopy (u v a b m n : ℝ) := ramp u a m ∪ ramp v b n ∪ upper u v m n
def bent (u v a b : ℝ) := pin u a 1 ∪ pin v b 1 ∪ arc (u,a,1) (v,b,1)

theorem ramp_Z {P : Rule} (g : ∀ x y z w, rise u a m x y z w → P x y z w) :
    Wires .Z P (tent u a m) (ramp u a m) := by
  rw [ramp,thirds3]
  simp only [step_stay]
  refine .join (.join (.Z ?_) (.Z ?_)) (.Z ?_)
  · intro r l k
    apply g
    rw [stay,entry0]
    exact ⟨rfl,r,l,by linarith,rfl,by simp [peak_left l k,blend],by unfold atStep blend;ring⟩
  · intro r l k
    apply g
    rw [stay,entry1,stay]
    exact ⟨rfl,1+r,by linarith,by linarith,rfl,(peak_mid l k).symm,by unfold atStep blend;ring⟩
  · intro r l k
    apply g
    rw [stay,entry2]
    exact ⟨rfl,3-r,by linarith,by linarith,rfl,by simp [peak_right l k,blend],by unfold atStep blend;ring⟩

theorem Window.raise (r : Window A u v a b m n) :
    Iso ((A∪joints u v a b m n)∪middle u v m n) (A∪canopy u v a b m n) := by
  rw [union_assoc]
  refine Wires.iso (d:=.Z) (.join (r.poly.fixed ?_)
    (.join (.join (ramp_Z ?_) (ramp_Z ?_)) (corridor_Z ?_))) r.safe
  · exact fun _ _ _ h => .inl ⟨h,rfl⟩
  · exact fun _ _ _ _ h => .inr (.inl h)
  · exact fun _ _ _ _ h => .inr (.inr (.inl h))
  · exact fun t l k => .inr (.inr (.inr ⟨t,l,k,rfl,rfl,rfl,rfl⟩))

def tipRule (u a m x z y w : ℝ) :=
  x=u ∧ 0<z ∧ z<1 ∧ y=blend z a m ∧ w=a

def endRule (u v a b m n x z y w : ℝ) :=
  z=1 ∧ ∃ t, (0:ℝ)≤t ∧ t≤3 ∧ x=atStep u v t ∧ y=crossAt m n t ∧ w=atStep a b t

def unfoldRule (u v a b m n x z y w : ℝ) :=
  ((z=0 ∨ ¬span u v x) ∧ w=y) ∨ tipRule u a m x z y w ∨
    tipRule v b n x z y w ∨ endRule u v a b m n x z y w

theorem unfold_rule (g : unfoldRule u v a b m n x z y w) :
    (z=0 ∨ ¬span u v x) ∧ w=y ∨ (0<z ∧ span u v x) ∧
      (tipRule u a m x z y w ∨ tipRule v b n x z y w ∨ endRule u v a b m n x z y w) := by
  rcases g with k|k
  · exact .inl k
  refine .inr ⟨?_,k⟩
  rcases k with k|k|⟨rfl,t,l,h,rfl,_⟩
  · exact ⟨k.2.1,k.1.symm ▸ span.left ..⟩
  · exact ⟨k.2.1,k.1.symm ▸ span.right ..⟩
  exact ⟨one_pos,step_span l h ..⟩

theorem unfold_safe (e : u<v) : Safe (unfoldRule u v a b m n) := by
  intro x z y w t h g k
  rcases unfold_rule g with ⟨s,rfl⟩|⟨l,p⟩ <;> rcases unfold_rule k with ⟨f,rfl⟩|⟨d,q⟩
  · exact ⟨id,id⟩
  · exact (s.elim (fun a => d.1.ne' a) (fun a => a d.2)).elim
  · exact (f.elim (fun a => l.1.ne' a) (fun a => a l.2)).elim
  have a : y=t ∧ w=h := by
    rcases p with p|p|⟨g₀,i,_,_,i₀,a₀,b₀⟩ <;> rcases q with q|q|⟨g₁,j,_,_,j₀,a₁,b₁⟩
    all_goals try solve | unfold tipRule at *;grind
    rw [uniq_step e.ne (i₀.symm.trans j₀)] at a₀ b₀
    exact ⟨a₀.trans a₁.symm,b₀.trans b₁.symm⟩
  rw [a.1,a.2];simp

theorem Window.unpack (r : Window A u v a b m n) :
    Iso (A∪canopy u v a b m n) (A∪bent u v a b) := by
  refine Wires.iso (P:=unfoldRule u v a b m n) (d:=.Y) (.join (r.poly.fixed ?_)
    (.join (.join (.Y ?_) (.Y ?_)) (corridor_Y ?_))) (unfold_safe r.lt)
  · intro x z y h
    refine .inl ⟨?_,rfl⟩
    exact or_iff_not_imp_right.mpr fun t => r.stripe _ _ _ h (not_not.mp t)
  · intro t l k
    simp only [stay,show blend t 0 1=t by simp [blend]]
    rcases l.eq_or_lt with rfl|l
    · exact .inl ⟨.inl rfl,by simp [blend]⟩
    rcases k.eq_or_lt with rfl|k
    · exact .inr (.inr (.inr ⟨rfl,0,le_rfl,by norm_num,by simp,
        by simp [cross_left zero_le_one,blend],by simp⟩))
    exact .inr (.inl ⟨rfl,l,k,rfl,rfl⟩)
  · intro t l k
    simp only [stay,show blend t 0 1=t by simp [blend]]
    rcases l.eq_or_lt with rfl|l
    · exact .inl ⟨.inl rfl,by simp [blend]⟩
    rcases k.eq_or_lt with rfl|k
    · exact .inr (.inr (.inr ⟨rfl,3,by norm_num,le_rfl,by simp,
        by simp [cross_right (by norm_num : (2:ℝ)≤3),blend],by simp⟩))
    exact .inr (.inr (.inl ⟨rfl,l,k,rfl,rfl⟩))
  exact fun t l k => .inr (.inr (.inr ⟨rfl,t,l,k,rfl,rfl,rfl⟩))

theorem Window.bypass (r : Window A u v a b m n) (p : x≠u) (q : x≠v)
    (e : ∀ y z, (x,y,z)∉A) :
    Iso (A∪joint u v a b m n x) (A∪bent u v a b) :=
  (r.drop p q e).trans (r.raise.trans r.unpack)

end
end HardPetal.Board
