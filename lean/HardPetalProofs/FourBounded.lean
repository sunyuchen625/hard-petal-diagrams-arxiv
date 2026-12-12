import DescentPath
namespace PetalDescent
open HardPetal
private theorem boundedDel {p q : Word} {B : Nat} (h : DeleteCyclic p q) (hp : p.length≤B) :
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
end PetalDescent
