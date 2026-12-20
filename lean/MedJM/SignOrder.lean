import SignSwap

namespace HardPetal.Sign
noncomputable section
variable {p s t : Word} {m w x y a b c d : ℕ}

def Ahead (p : Word) (a b c d : ℕ) :=
  ∃ u v : Word, p=u++v ∧ a∈u ∧ b∈u ∧ c∈v ∧ d∈v

theorem Ahead.cons (u : Ahead p a b c d) (i : ℕ) : Ahead (i::p) a b c d := by
  obtain ⟨l,r,e,h,k,q,t⟩ := u
  exact ⟨i::l,r,by rw [e]; rfl,by simp [h],by simp [k],q,t⟩

theorem Ahead.row (u : Ahead p a b c d) (n : p.Nodup) (e : p=s++t) :
    (c∈s → a∈s) ∧ (d∈s → b∈s) := by
  obtain ⟨l,r,z,h,k,q,v⟩ := u
  rw [z] at n
  have dis := (List.nodup_append.mp n).2.2
  rcases List.append_eq_append_iff.mp (z.symm.trans e) with ⟨j,rfl,_⟩|⟨j,rfl,_⟩
  · simp [h,k]
  · exact ⟨fun t => (dis _ (List.mem_append_left _ t) _ q rfl).elim,
      fun t => (dis _ (List.mem_append_left _ t) _ v rfl).elim⟩

theorem order {p : Word} (g : m+2≤w) (a : Edge p m (w+1)) (b : Edge p (m+1) w) :
    Ahead p m (w+1) (m+1) w ∨ Ahead p (m+1) w m (w+1) := by
  match p with
  | [] | [_] => obtain ⟨_,_,z,_⟩ := a; simp [pairsAdj] at z
  | x::y::p =>
    rcases Edge.step.mp a with u|u <;> rcases Edge.step.mp b with v|v
    · unfold Joins at *; omega
    · left
      refine ⟨[x,y],p,rfl,?_,?_,v.mem⟩ <;> simp <;> unfold Joins at u <;> omega
    · right
      refine ⟨[x,y],p,rfl,?_,?_,u.mem⟩ <;> simp <;> unfold Joins at v <;> omega
    · exact (order g u v).imp (fun h => (h.cons y).cons x) (fun h => (h.cons y).cons x)

theorem jump (g : m+2≤w) (n : s.Nodup) (i : ℕ) (k : i=m ∨ i=w) :
    let change := mask (s.map (swapMW m w)) (i+1)-mask s (i+1)
    let diff := mask s i-mask s (i+2)
    ((i+1∈s → i∈s) → change=diff) ∧ ((i∈s → i+1∈s) → change= -diff) := by
  have d : (s.map (swapMW m w)).Nodup :=
    n.map (Function.LeftInverse.injective (swapMW_invol m w g))
  have c : swapMW m w i=i+1 := by unfold swapMW; split_ifs <;> omega
  dsimp
  rw [adjacent i _ d,unchanged g (by omega) (by omega),
    adjacent (i+1) _ n,adjacent i _ n]
  simp only [swapped_mem g,c]
  by_cases a : i∈s <;> by_cases b : i+1∈s <;> simp [a,b]
  ring

end
end HardPetal.Sign
