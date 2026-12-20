import TintInterval

namespace HardPetal.Tint
open Sign (Edge Paired Good Inside Joins Outside)
noncomputable section
variable {m w x y : ℕ} {L : Dual} {p : Word} {d : Dye}

theorem align (d : Dye) {p : Word} (g : m+2≤w) (k : p.length%2=0) (v : Paired m w p)
    {i j : ℕ} (q : (i=m ∧ j=w+2) ∨ (i=m+1 ∧ j=w+1) ∨ (i=m+2 ∧ j=w)) :
    mask d p i=mask d p j := by
  match p with
  | [] => rfl
  | [_] => simp at k
  | x::y::p =>
    obtain ⟨u,b⟩ := v.step
    have e : (i≤x ∧ x<j) ↔ (i≤y ∧ y<j) := by
      unfold Good Joins Inside Outside at u
      omega
    have r : test d x i * test d.turn y i=test d x j * test d.turn y j := by
      unfold test
      have : i≤j := by omega
      split_ifs <;> first | omega | simp
    simp only [cons,Pi.mul_apply,Dye.next,←mul_assoc,r,align d g (by simp at k; omega) b q]

theorem vanishes {p : Word} (g : m+2≤w) (k : p.length%2=0) (v : Paired m w p)
    (f : Edge p (m+1) w) (e : Ends d L p) : L (part m w (mask d p))=0 := by
  match p with
  | [] => obtain ⟨_,_,z,_⟩ := f; simp [pairsAdj] at z
  | [_] => simp at k
  | x::y::p =>
    have k' : p.length%2=0 := by simp at k; omega
    have a := e.total k
    have b := e.step.total k'
    rw [propagate v.step.1 a b]
    rcases Edge.step.mp f with t|t
    · obtain ⟨c,u⟩ := innerPair d g t p
      have z := congrArg L u
      rw [map_sub,b,a,sub_zero,map_smul,smul_eq_mul] at z
      exact (mul_eq_zero.mp z.symm).resolve_left (sub_ne_zero.mpr c.neq.symm)
    · exact vanishes g k' v.step.2 t e.step

theorem balance {p : Word} (g : m+2≤w) (k : p.length%2=0) (v : Paired m w p)
    (f : Edge p m (w+1)) (e : Ends d L p) (c : L (part m w (mask d p))=0) :
    L (delta (m+1))+L (delta (w+1))=0 := by
  match p with
  | [] => obtain ⟨_,_,z,_⟩ := f; simp [pairsAdj] at z
  | [_] => simp at k
  | x::y::p =>
    have k' : p.length%2=0 := by simp at k; omega
    have a := e.total k
    have b := e.step.total k'
    have c' := (propagate v.step.1 a b).mp c
    rcases Edge.step.mp f with t|t
    · obtain ⟨q,u⟩ := outerPair d g t p
      have z := congrArg L u
      have s : mask d p (m+1)=mask d p (w+1) :=
        align d g k' v.step.2 (.inr (.inl ⟨rfl,rfl⟩))
      rw [map_sub,b,a,sub_zero,map_smul,map_add,map_add,c',zero_add,map_smul,map_smul,
        s,←smul_add,smul_eq_mul,smul_eq_mul] at z
      have i := (mul_eq_zero.mp z.symm).resolve_left (sub_ne_zero.mpr q.neq.symm)
      have h : mask d p (w+1)*mask d.turn p (w+1)=1 := congrFun (invMask d p) _
      have r : mask d p (w+1) ≠ 0 := fun t => by simp [t] at h
      exact (mul_eq_zero.mp i).resolve_left r
    · exact balance g k' v.step.2 t e.step c'

end
end HardPetal.Tint
