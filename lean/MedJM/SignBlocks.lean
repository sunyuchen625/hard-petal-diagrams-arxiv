import SignInsert

/-! The two distinguished pairs are disjoint. Each other pair lies
either strictly between the four heights or entirely outside them.
Here and below the original order within a pair is arbitrary. -/
namespace HardPetal.Sign
noncomputable section

def Joins (x y a b : ℕ) := x=a ∧ y=b ∨ x=b ∧ y=a
def Edge (p : Word) (a b : ℕ) := ∃ x y, (x,y)∈pairsAdj p ∧ Joins x y a b
def Inside (m w x : ℕ) := m+2≤x ∧ x<w
def Outside (m w x : ℕ) := x<m ∨ w+1<x
def Good (m w x y : ℕ) :=
  Joins x y m (w+1) ∨ Joins x y (m+1) w ∨
  Inside m w x ∧ Inside m w y ∨ Outside m w x ∧ Outside m w y

def Paired (m w : ℕ) (p : Word) := ∀ x y, (x,y)∈pairsAdj p → Good m w x y

variable {p : Word} {x y a b c d m w : ℕ}

theorem joins : samePair x y a b=true ↔ Joins x y a b := by
  simp [samePair,Joins]

theorem edge : (∃ e∈pairsAdj p, samePair e.1 e.2 a b=true) ↔ Edge p a b := by
  constructor
  · rintro ⟨⟨u,v⟩,h,z⟩; exact ⟨u,v,h,joins.mp z⟩
  · rintro ⟨u,v,h,z⟩; exact ⟨(u,v),h,joins.mpr z⟩

theorem Edge.mem (h : Edge p a b) : a∈p ∧ b∈p := by
  obtain ⟨x,y,t,r⟩ := h
  have k := mem_pairsAdj_mem' p x y t
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact k
  · exact k.symm

theorem Edge.step : Edge (x::y::p) a b ↔ Joins x y a b ∨ Edge p a b := by
  constructor
  · rintro ⟨u,v,h,z⟩
    simp only [pairsAdj,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|h
    · exact .inl z
    · exact .inr ⟨u,v,h,z⟩
  · rintro (h|⟨u,v,h,z⟩)
    · exact ⟨x,y,by simp [pairsAdj],h⟩
    · exact ⟨u,v,by simp [pairsAdj,h],z⟩

theorem Edge.separate {p : Word} (u : p.Nodup) (h : Edge p a b) (z : (x,y)∈pairsAdj p) :
    Joins x y a b ∨ (x≠a ∧ x≠b ∧ y≠a ∧ y≠b) := by
  match p with
  | [] | [_] => simp [pairsAdj] at z
  | i::j::r =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at u
    simp only [pairsAdj,List.mem_cons,Prod.mk.injEq] at z
    rcases z with ⟨rfl,rfl⟩|z
    · rcases Edge.step.mp h with h|h
      · exact .inl h
      obtain ⟨ha,hb⟩ := h.mem
      right; exact ⟨fun e => u.1.2 (e ▸ ha),fun e => u.1.2 (e ▸ hb),
        fun e => u.2.1 (e ▸ ha),fun e => u.2.1 (e ▸ hb)⟩
    · rcases Edge.step.mp h with h|h
      · obtain ⟨hx,hy⟩ := mem_pairsAdj_mem' _ _ _ z
        have q (i) (hi : i∈r) : i≠a ∧ i≠b := by
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
            constructor <;> rintro rfl <;> first | exact u.1.2 hi | exact u.2.1 hi
        exact .inr ⟨(q x hx).1,(q x hx).2,q y hy⟩
      · exact h.separate u.2.2 z

theorem regular (g : m+2≤w) (u : p.Nodup) (h : Edge p m (w+1)) (k : Edge p (m+1) w)
    (v : ∀ e∈pairsAdj p, validOtherPair m w e.1 e.2=true) : Paired m w p := by
  intro x y z
  rcases h.separate u z with t|t
  · exact .inl t
  rcases k.separate u z with q|q
  · exact .inr (.inl q)
  have i : validOtherPair m w x y=true := v (x,y) z
  simp only [validOtherPair,Bool.or_eq_true,joins,beq_iff_eq] at i
  rcases i with (i|i)|i
  · exact .inl i
  · exact .inr (.inl i)
  right; right
  unfold Inside Outside
  have e := congrArg (· = true) i
  simp only [decide_eq_true_eq,Bool.and_eq_true] at e
  have := Iff.of_eq e
  omega

end
end HardPetal.Sign
