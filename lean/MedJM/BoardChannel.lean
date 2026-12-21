import BoardTunnel

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

def slope3 (p q a b c d : ℝ) :=
  arc (p,a,c) (atStep p q 1,atStep a b 1,d) ∪
  arc (atStep p q 1,atStep a b 1,d) (atStep p q 2,atStep a b 2,d) ∪
  arc (q,b,c) (atStep p q 2,atStep a b 2,d)

def channel (u v a b p q : ℝ) :=
  lead u v a b p q ∪ slope3 p q a b (-1) (-2)

def drift (u v a b x p q y z i j : ℝ) :=
  (0≤z ∧ i=j) ∨
  (-1<z ∧ z<0 ∧ ((y=a ∧ i=blend (-z) u x ∧ j=blend (-z) u p) ∨
    (y=b ∧ i=blend (-z) v x ∧ j=blend (-z) v q))) ∨
  (z≤ -1 ∧ i=x ∧ ∃ r, y=atStep a b r ∧ j=atStep p q r)

variable {A : Set V} {u v a b x y p q i j z w t : ℝ}

theorem drift_safe (e : a≠b) : Safe (drift u v a b x p q) := by
  intro y z i j h k f g
  by_cases l : 0≤z
  · simp [drift,l,not_lt.mpr l,show ¬z≤ -1 by linarith] at f g
    rw [f,g];exact ⟨id,id⟩
  have d : i=h ∧ j=k := by
    by_cases m : -1<z
    · simp [drift,l,m,not_le.mpr m] at f g
      grind
    simp [drift,l,m] at f g
    obtain ⟨_,rfl,r,a₀,rfl⟩ := f
    obtain ⟨_,rfl,s,a₁,rfl⟩ := g
    rw [uniq_step e (a₀.symm.trans a₁)]
    exact ⟨rfl,rfl⟩
  rw [d.1,d.2];simp

theorem travel (e : a≠b) (f : Poly A) (g : ∀ i j z, (i,j,z)∈A → 0≤z) :
    Iso (A∪tunnel u v a b x) (A∪channel u v a b p q) := by
  refine Wires.iso (d:=.X) (P:=drift u v a b x p q) (.join (f.fixed ?_)
    (.join (.join (.X ?_) (.X ?_)) (.join (.join (.X ?_) (.X ?_)) (.X ?_)))) (drift_safe e)
  · exact fun j z i m => .inl ⟨g i j z m,rfl⟩
  · intro r l k
    rw [stay,show blend r 0 (-1)= -r by simp [blend]]
    rcases l.eq_or_lt with rfl|l
    · exact .inl ⟨by simp,by simp [blend]⟩
    rcases k.eq_or_lt with rfl|k
    · exact .inr (.inr ⟨le_rfl,by simp [blend],0,by simp,by simp [blend]⟩)
    exact .inr (.inl ⟨by linarith,by linarith,.inl ⟨rfl,by rw [neg_neg],by rw [neg_neg]⟩⟩)
  · intro r l k
    rw [stay,show blend r 0 (-1)= -r by simp [blend]]
    rcases l.eq_or_lt with rfl|l
    · exact .inl ⟨by simp,by simp [blend]⟩
    rcases k.eq_or_lt with rfl|k
    · exact .inr (.inr ⟨le_rfl,by simp [blend],3,by simp,by simp [blend]⟩)
    exact .inr (.inl ⟨by linarith,by linarith,.inr ⟨rfl,by rw [neg_neg],by rw [neg_neg]⟩⟩)
  all_goals
    intro r l k
    simp only [stay,entry0,entry1,entry2]
    exact .inr (.inr ⟨by first | unfold blend;linarith | norm_num,rfl,_,rfl,rfl⟩)

theorem roll {X : ℝ} (e : Room A u v a b x) (f : Room A u v a b X) :
    Iso (A∪arch u v a b x) (A∪arch u v a b X) := by
  have t := travel (u:=u) (v:=v) (x:=x) (p:=X) (q:=X) e.ne e.poly e.base
  have d : channel u v a b X X=tunnel u v a b X := by
    simp [channel,tunnel,slope3,arc3,atStep]
  rw [d] at t
  exact e.route.trans (t.trans f.route.symm)

end
end HardPetal.Board
