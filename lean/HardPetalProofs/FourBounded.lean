import DescentPath
namespace PetalDescent
open HardPetal
theorem boundedDel {p q : Word} {B : Nat} (h : DeleteCyclic p q) (hp : p.length≤B) :
    ReachableBounded B p q := by
  obtain ⟨r,s,c,d,e⟩:=h
  have a:=cyclicEq_length c; have b:=cyclicEq_length e; have m:=tMinusAtHead_length d
  exact .step _ _ _ hp (.cyclic c) (.step _ _ _ (by omega) (.tMinus d)
    (.step _ _ _ (by omega) (.cyclic e) (.refl _ (by omega))))
theorem firstDescent {k : Nat} (hk : 1≤k) :
    ReachableBounded (4*k+5) (linearWord (2*k+1)) (W (k-1)) ∧ (W (k-1)).length=4*k+1 := by
  obtain ⟨u,v,w,w',f,ins,base,ex,d₁,d₂,rfl,uL,vL,wL,mL,fL⟩:=fourMoves k hk
  refine ⟨.step _ _ _ (by simp; omega) (.tPlus ins) (.step _ _ _ (by omega) (.cyclic base)
    (.step _ _ _ (by omega) (.xMove ex) ((boundedDel d₁ (by omega)).trans (boundedDel d₂ (by omega))))),fL⟩

/-- An even cap can be lowered by one because all intermediate words
have odd length. -/
private theorem oddCap {B : Nat} {p q : Word} (hodd : B%2 = 1)
    (hp : IsPetalWord p) (h : ReachableBounded (B+1) p q) :
    ReachableBounded B p q := by
  induction h with
  | refl p hle => exact .refl p (by have := hp.1; omega)
  | step p r q hle hm _ ih =>
    exact .step p r q (by have := hp.1; omega) hm (ih (hm.preserves_isPetalWord hp))

theorem fourFirstDecreaseIff {k B : Nat} (hk : 1 ≤ k) :
    (∃ q, ReachableBounded B (linearWord (2*k+1)) q ∧ q.length < 4*k+3) ↔
      4*k+5 ≤ B := by
  constructor
  · rintro ⟨q,h,hq⟩
    apply Nat.le_of_not_gt
    intro b
    apply linearWord_hard_all (2*k+1) (by omega) q (by omega)
    exact oddCap (by omega) (linearWord_isPetalWord _) (h.mono (by omega))
  · intro h
    obtain ⟨p,l⟩ := firstDescent hk
    exact ⟨_,p.mono h,by omega⟩

#print axioms fourFirstDecreaseIff
end PetalDescent
