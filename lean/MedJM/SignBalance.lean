import SignInterval

namespace HardPetal.Sign
noncomputable section
variable {m w x y : ℕ} {L : Dual} {p : Word}

theorem Paired.step (v : Paired m w (x::y::p)) : Good m w x y ∧ Paired m w p :=
  ⟨v x y (by simp [pairsAdj]),fun i j h => v i j (by simp [pairsAdj,h])⟩

theorem Paired.align {p : Word} (g : m+2≤w) (k : p.length%2=0) (v : Paired m w p)
    {i j : ℕ} (q : (i=m ∧ j=w+2) ∨ (i=m+1 ∧ j=w+1) ∨ (i=m+2 ∧ j=w)) :
    mask p i=mask p j := by
  match p with
  | [] => rfl
  | [_] => simp at k
  | x::y::p =>
    obtain ⟨u,b⟩ := v.step
    have e : (i≤x ∧ x<j) ↔ (i≤y ∧ y<j) := by
      unfold Good Joins Inside Outside at u
      omega
    have r : test x i * test y i=test x j * test y j := by
      unfold test
      have : i≤j := by omega
      split_ifs <;> first | omega | simp
    simp only [mask_cons,Pi.mul_apply,←mul_assoc,r,b.align g (by simp at k; omega) q]

theorem vanishes {p : Word} (g : m+2≤w) (k : p.length%2=0) (v : Paired m w p)
    (f : Edge p (m+1) w) (e : Ends L p) : L (part m w (mask p))=0 := by
  match p with
  | [] => obtain ⟨_,_,z,_⟩ := f; simp [pairsAdj] at z
  | [_] => simp at k
  | x::y::p =>
    have k' : p.length%2=0 := by simp at k; omega
    have a := e.total k
    have b := e.step.total k'
    rw [propagate v.step.1 a b]
    rcases Edge.step.mp f with t|t
    · have z := congrArg L (innerPair g t p)
      rw [map_sub,b,a,sub_zero,map_add] at z
      exact doubled z.symm
    · exact vanishes g k' v.step.2 t e.step

theorem balance {p : Word} (g : m+2≤w) (k : p.length%2=0) (v : Paired m w p)
    (f : Edge p m (w+1)) (e : Ends L p) (c : L (part m w (mask p))=0) :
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
    · have z := congrArg L (outerPair g t p)
      have s : mask p (m+1)=mask p (w+1) := v.step.2.align g k' (.inr (.inl ⟨rfl,rfl⟩))
      rw [map_sub,b,a,sub_zero,map_smul,map_add,map_add,c',zero_add,map_smul,map_smul,
        s,←smul_add,smul_eq_mul,two_mul] at z
      have t' := congrArg (fun y : F => mask p (w+1) * y) (doubled z.symm)
      have u : mask p (w+1)*mask p (w+1)=1 := congrFun (square p) _
      simpa only [smul_eq_mul,←mul_assoc,u,one_mul,mul_zero] using t'
    · exact balance g k' v.step.2 t e.step c'

end
end HardPetal.Sign
