import FourMoves
namespace PetalDescent
open HardPetal
abbrev oddPart (j : Nat) := block 3 (2*j+1)
abbrev evenPart (j : Nat) := block 4 (2*j+1)
def W (j : Nat) := [0]++oddPart j++[1]++evenPart j++[2]
def middle (j : Nat) := [0]++oddPart j++[4*j+5,4*j+6,1]++evenPart j++[2]
def exchanged (j : Nat) := (based j).map (swapMW 1 (X j))
def DeleteCyclic (p q : Word) := ∃r s,CyclicEq p r ∧ TMinusAtHead r s ∧ CyclicEq s q
private theorem deleteCyclic (L R : Word) (x y : Nat) (hu : x+1=y ∨ y+1=x) :
    DeleteCyclic (L++[x,y]++R) ((L++R).map (fun z=>if z<min x y then z else z-2)) := by
  let f := fun z=>if z<min x y then z else z-2
  refine ⟨x::y::(R++L),(R++L).map f,?_,⟨x,y,R++L,rfl,hu,rfl⟩,?_⟩
  · refine ⟨L.length,?_⟩
    simpa [List.append_assoc] using rotPos_append_swap L ([x,y]++R) (Or.inr (by simp))
  · cases R with
    | nil => simp [cyclicEq_refl,f]
    | cons r s =>
      refine ⟨((r::s).map f).length,?_⟩
      simpa [List.map_append,f] using rotPos_append_swap ((r::s).map f) (L.map f) (Or.inl (by simp))
private theorem memShort {j x : Nat} (h : x∈oddPart j ∨ x∈evenPart j) : 3≤x ∧ x≤4*j+4 := by
  rcases h with h|h <;> obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h <;> simp at hi ⊢ <;> omega
private theorem fixed {L : Word} {f : Nat→Nat} (h : ∀x∈L,f x=x) : L.map f=L := by
  simpa using (List.map_congr_left (g:=id) h)
private theorem tailA (j : Nat) : A j=oddPart j++[4*j+5] := by
  change block 3 ((2*j+1)+1)=_; rw [lastBlock]; congr 2; omega
private theorem tailB (j : Nat) : B j=evenPart j++[4*j+6] := by
  change block 4 ((2*j+1)+1)=_; rw [lastBlock]; congr 2; omega
private theorem exchangeShape (j : Nat) :
    exchanged j=([0]++oddPart j++[4*j+5,4*j+8,1]++evenPart j)++[4*j+6,4*j+7]++[2] := by
  have inO : (oddPart j).map (swapMW 1 (X j))=oddPart j := fixed (fun x h=>by
    have H:=memShort (Or.inl h); simp [swapMW,X]; (repeat' split) <;> omega)
  have inE : (evenPart j).map (swapMW 1 (X j))=evenPart j := fixed (fun x h=>by
    have H:=memShort (Or.inr h); simp [swapMW,X]; (repeat' split) <;> omega)
  simp only [exchanged,based,pre,post,tailA,tailB,List.map_append,inO,inE,List.map_cons,List.map_nil]
  simp (disch := omega) [swapMW,X,List.append_assoc]
private theorem delShape {j : Nat} (d : Nat) (hd : 4*j+4<d) :
    (oddPart j).map (fun z=>if z<d then z else z-2)=oddPart j ∧
    (evenPart j).map (fun z=>if z<d then z else z-2)=evenPart j := by
  constructor
  · apply fixed; intro x hx; have H:=memShort (Or.inl hx); simp [show x<d by omega]
  · apply fixed; intro x hx; have H:=memShort (Or.inr hx); simp [show x<d by omega]
theorem firstDelete (j : Nat) : DeleteCyclic (exchanged j) (middle j) := by
  rw [exchangeShape]
  have g:=deleteCyclic ([0]++oddPart j++[4*j+5,4*j+8,1]++evenPart j) [2] (4*j+6) (4*j+7) (Or.inl rfl)
  obtain ⟨O,E⟩:=delShape (j:=j) (4*j+6) (by omega)
  simpa (disch := omega) [middle,Nat.min_eq_left,List.map_append,O,E,List.append_assoc] using g
theorem secondDelete (j : Nat) : DeleteCyclic (middle j) (W j) := by
  have g:=deleteCyclic ([0]++oddPart j) ([1]++evenPart j++[2]) (4*j+5) (4*j+6) (Or.inl rfl)
  obtain ⟨O,E⟩:=delShape (j:=j) (4*j+5) (by omega)
  simpa (disch := omega) [middle,W,Nat.min_eq_left,List.map_append,O,E,List.append_assoc] using g
theorem fourMoves (k : Nat) (hk : 1≤k) :
    ∃u v w w' f,TPlusStep (linearWord (2*k+1)) u ∧ CyclicEq u v ∧ XMoveAtZero v w ∧
      DeleteCyclic w w' ∧ DeleteCyclic w' f ∧ f=W (k-1) ∧
      u.length=4*k+5 ∧ v.length=4*k+5 ∧ w.length=4*k+5 ∧ w'.length=4*k+3 ∧ f.length=4*k+1 := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  refine ⟨pre j++post j,based j,exchanged j,middle j,W j,?_,baseChange j,exchange j,firstDelete j,secondDelete j,rfl,?_⟩
  · rw [show 2*j.succ+1=2*j+3 by omega]; exact insert j
  · simp [based,pre,post,exchanged,middle,W]; omega
end PetalDescent
