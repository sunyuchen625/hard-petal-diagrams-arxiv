import BoardRoof

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {u v a b m n x y z i j t s r : ℝ} {A : Set V}

def pullback (u v a b r y z i j : ℝ) :=
  if z=0 then
    if y=b then ∃ h, i=blend h r v ∧ j=blend h r u else i=j
  else
    (¬span u v i ∧ i=j) ∨
    (span u v i ∧ j=u ∧ ∃ h, i=blend h u v ∧ y=blend h a b)

theorem pull_safe (e : a≠b) (l : ¬span u v r) : Safe (pullback u v a b r) := by
  intro y z i j t s h k
  unfold pullback at h k
  split_ifs at h k
  · obtain ⟨c,rfl,rfl⟩ := h
    obtain ⟨d,rfl,rfl⟩ := k
    have p : (r<v ↔ r<u) ∧ (v<r ↔ u<r) := by unfold span at l;grind
    exact order_line p.1 p.2
  · rw [h,k];exact ⟨id,id⟩
  have base := span.left u v
  rcases h with ⟨p,rfl⟩|⟨p,rfl,c,q,m⟩ <;>rcases k with ⟨f,rfl⟩|⟨f,rfl,d,g,n⟩
  · exact ⟨id,id⟩
  · unfold span at p f base;grind
  · unfold span at p f base;grind
  · rw [uniq_blend e (m.symm.trans n)] at q;rw [q,g];simp

theorem pull_col (e : a≠b) (h : i=u ∧ y=a ∨ i=v ∧ y=b) :
    pullback u v a b r y z i u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold pullback;split
    · simp
    exact .inr ⟨span.left ..,rfl,0,by simp [blend],by simp [blend]⟩
  unfold pullback;split
  · simp only [ite_true];exact ⟨1,by simp [blend],by simp [blend]⟩
  exact .inr ⟨span.right ..,rfl,1,by simp [blend],by simp [blend]⟩

theorem collapse (p : Poly A) (e : a≠b) (l : ¬span u v r)
    (h : ∀ i y z, (i,y,z)∈A → span u v i → z=0)
    (g : ∀ i, (i,b,0)∈A → i=r) (c : ℝ) :
    Iso ((A∪(flat c u a ∪ flat r v b))∪bent u v a b) (A∪arch c r a b u) := by
  unfold arch cap top
  rw [←union_assoc A (arms c r a b u),union_right_comm (pin u a 1)]
  refine Wires.iso (d:=.X) (P:=pullback u v a b r)
    (.join (.join (p.fixed ?_) (.join (.X ?_) (.X ?_)))
      (.join (.join (.X ?_) (.X ?_)) (.X ?_))) (pull_safe e l)
  · intro y z i m
    change (i,y,z)∈A at m
    unfold pullback
    split
    next k =>
      split
      next f =>
        subst y z
        rw [g _ m]
        exact ⟨0,by simp [blend],by simp [blend]⟩
      rfl
    next k => exact .inl ⟨mt (h _ _ _ m) k,rfl⟩
  · intro d _ _;simp [pullback,e]
  · intro d _ _;simp only [stay,pullback,ite_true];exact ⟨d,rfl,rfl⟩
  · intro d _ _;simp only [stay];exact pull_col e (.inl ⟨rfl,rfl⟩)
  · intro d _ _;simp only [stay];exact pull_col e (.inr ⟨rfl,rfl⟩)
  intro d j k;simp only [stay,pullback,one_ne_zero,ite_false]
  exact .inr ⟨between j k ..,trivial,d,rfl,rfl⟩

end
end HardPetal.Board
