import FourBounded
import HardPetalReferee

/-! The seven moves from L_(4k+1), with k = j+2.  The lists are based at
the actual exchange heights. Cyclic changes of the starting point do not
count as moves. The lower bound comes from the independent cut analysis. -/
namespace PetalDescent.Seven
open HardPetal

private abbrev t (j : Nat) := 4*j+11
private abbrev e (j : Nat) := block 8 (2*j+2)
private abbrev o (j : Nat) := block 7 (2*j+2)
private abbrev a (j : Nat) := block 8 (2*j+1)
private abbrev b (j : Nat) := block 7 (2*j+1)

private def old (j : Nat) := [0] ++ block 4 (2*j+4) ++ [1] ++ block 5 (2*j+3)
private def first (j : Nat) := old j ++ [3,2]
private def front (j : Nat) := [0,6] ++ e j ++ [t j+1,3,1]
private def rear (j : Nat) := [2] ++ o j ++ [t j,5,4]
private def left (j : Nat) := [2] ++ o j ++ [t j,5,3,1]
private def right (j : Nat) := [6] ++ e j ++ [t j+1,4,0]
private def after (j : Nat) := [6] ++ e j ++ [t j,5,0,2] ++ o j ++ [t j+1,4,3,1]
private def mid (j : Nat) := [6] ++ a j ++ [5,0,2] ++ o j ++ [t j-1,4,3,1]
private def low (j : Nat) := [6] ++ a j ++ [5,0,2] ++ b j ++ [4,3,1]

def endpoint (j : Nat) : Word :=
  [4] ++ block 6 (2*j+1) ++ [3,0,2] ++ block 5 (2*j+1) ++ [1]

private theorem shifted {s m : Nat} (n : Nat) (h : m ≤ s) :
    (block s n).map (gShift m) = block (s+2) n := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp [gShift]; split <;> omega

private theorem addOne (j : Nat) :
    TPlusStep (linearWord (2*j+4)) ([3,2] ++ old j) := by
  refine ⟨0,2,true,by omega,by simp; omega,?_⟩
  rw [linBlocks]
  change _ = tPlusAt ((0::block 2 (2*j+4)) ++ (1::block 3 (2*j+3))) 0 2 true
  simp only [tPlusAt,List.map_append,List.map_cons,shifted _ (show 2≤2 by decide),
    shifted _ (show 2≤3 by decide)]
  simp [old,gShift]

private theorem tails (j : Nat) :
    block 6 (2*j+4) = [6] ++ e j ++ [t j+1] ∧
    block 7 (2*j+3) = o j ++ [t j] := by
  constructor
  · change 6 :: block 8 ((2*j+2)+1) = _
    rw [lastBlock]; simp [e,t]; omega
  · rw [show 2*j+3 = (2*j+2)+1 by omega,lastBlock]; simp [o,t]; omega

private theorem addTwo (j : Nat) :
    TPlusStep (first j) (front j ++ rear j) := by
  let l := [0] ++ block 6 (2*j+4) ++ [3]
  let r := block 7 (2*j+3) ++ [5,4]
  have u : (first j).map (gShift 1) = l ++ r := by
    simp only [first,old,List.map_append,shifted _ (show 1≤4 by decide),
      shifted _ (show 1≤5 by decide)]
    simp [l,r,gShift,List.append_assoc]
  refine ⟨l.length, 1, false, by simp [first,old,l], by simp [first,old],?_⟩
  simp only [tPlusAt,u, List.take_left,List.drop_left]
  simp [l,r,(tails j).1,(tails j).2,front,rear,List.append_assoc]

private theorem cut (l r : Word) (h : l.length > 0) : CyclicEq (l++r) (r++l) :=
  ⟨_, rotPos_append_swap _ _ (Or.inl h)⟩

private theorem parts₁ (j : Nat) :
    pairsAtZero (rear j ++ front j) =
    pairsAdj (o j) ++ [(t j,5),(4,0)] ++ pairsAdj ([6] ++ e j ++ [t j+1]) ++ [(3,1)] := by
  let c := [6] ++ e j ++ [t j+1]
  have decomp : rear j ++ front j = 2 :: (o j ++ (t j :: 5 :: 4 :: 0 :: (c ++ [3,1]))) := by
    simp [rear,front,c,List.append_assoc]
  rw [decomp]; simp only [pairsAtZero]
  rw [pairsAdj_append_even _ _ (by simp <;> omega)]
  simp only [pairsAdj]
  rw [pairsAdj_append_even c _ (by simp [c]; omega)]
  simp [pairsAdj,c,List.append_assoc]

private theorem safe {s n u v : Nat} (h : (u,v) ∈ pairsAdj (block s n)) :
    s ≤ u ∧ s ≤ v ∧ u+2 ≤ s+2*n ∧ v+2 ≤ s+2*n := by
  obtain ⟨hu,hv⟩ := mem_pairsAdj_mem' _ _ _ h
  have := inBlock hu; have := inBlock hv; omega

private theorem swap₁ (j : Nat) : XMoveAtZero (rear j ++ front j) (left j ++ right j) := by
  have sz : (rear j ++ front j).length = 4*j+13 := by simp [front,rear]; omega
  refine ⟨by rw [sz]; omega,by rw [sz]; omega,0,3,by decide,by rw [sz]; omega,?_,?_,?_,?_⟩
  · exact ⟨(4,0),by rw [parts₁]; simp,by decide⟩
  · exact ⟨(3,1),by rw [parts₁]; simp,by decide⟩
  · rintro ⟨u,v⟩ huv
    rw [parts₁,← (tails j).1] at huv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at huv
    rcases huv with ((g|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|g)|⟨rfl,rfl⟩
    · have h := safe g
      simp [validOtherPair,show ¬u≤2 by omega,show ¬v≤2 by omega]
    · simp (disch := omega) [validOtherPair,samePair,t]
    · decide
    · have h := safe g
      simp [validOtherPair,show ¬u≤2 by omega,show ¬v≤2 by omega]
    · decide
  · have fx {s n : Nat} (h : 5≤s) : (block s n).map (swapMW 0 3) = block s n :=
      fixed (fun x hx => by have := inBlock hx; unfold swapMW; (repeat' split) <;> omega)
    simp only [front,rear,left,right,List.map_append,fx (show 5≤7 by decide),fx (show 5≤8 by decide)]
    simp (disch := omega) [swapMW,t,List.append_assoc]

private theorem parts₂ (j : Nat) :
    pairsAtZero (right j ++ left j) =
    pairsAdj (e j) ++ [(t j+1,4),(0,2)] ++ pairsAdj (o j) ++ [(t j,5),(3,1)] := by
  simp only [right,left,List.append_assoc,List.cons_append,List.nil_append,pairsAtZero]
  rw [pairsAdj_append_even (e j) _ (by simp <;> omega)]
  simp only [pairsAdj]
  rw [pairsAdj_append_even (o j) _ (by simp <;> omega)]
  simp [pairsAdj]

private theorem swap₂ (j : Nat) : XMoveAtZero (right j ++ left j) (after j) := by
  have sz : (right j ++ left j).length = 4*j+13 := by simp [right,left]; omega
  refine ⟨by rw [sz]; omega,by rw [sz]; omega,4,t j,by unfold t; omega,
    by rw [sz]; unfold t; omega,?_,?_,?_,?_⟩
  · exact ⟨(t j+1,4),by rw [parts₂]; simp,by simp [samePair]⟩
  · exact ⟨(t j,5),by rw [parts₂]; simp,by simp [samePair]⟩
  · rintro ⟨u,v⟩ huv
    rw [parts₂] at huv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at huv
    rcases huv with ((g|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|g)|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h := safe g
      simp [validOtherPair,show 6≤u by omega,show 6≤v by omega,
        show u≤4*j+10 by omega,show v≤4*j+10 by omega]
    · simp [validOtherPair,samePair]
    · simp [validOtherPair]
    · have h := safe g
      simp [validOtherPair,show 6≤u by omega,show 6≤v by omega,
        show u≤4*j+10 by omega,show v≤4*j+10 by omega]
    · simp [validOtherPair,samePair]
    · simp [validOtherPair]
  · have fx {s : Nat} (h : s=7 ∨ s=8) :
        (block s (2*j+2)).map (swapMW 4 (t j)) = block s (2*j+2) :=
      fixed (fun x hx => by
        have := inBlock hx; unfold swapMW t; (repeat' split) <;> omega)
    simp only [right,left,after,List.map_append,fx (Or.inl rfl),fx (Or.inr rfl)]
    simp (disch := omega) [swapMW,t,List.append_assoc]

private theorem firstDelete (j : Nat) : DeleteCyclic (after j) (mid j) := by
  have h := deleteCyclic ([6] ++ a j) ([5,0,2] ++ o j ++ [t j+1,4,3,1])
    (t j-1) (t j) (Or.inl (by unfold t; omega))
  have fx {s n : Nat} (hz : s+2*n ≤ t j) :
      (block s n).map (fun z => if z < t j-1 then z else z-2) = block s n :=
    fixed (fun x hx => by have := inBlock hx; split <;> omega)
  have e' : e j = a j ++ [t j-1] := by
    unfold e; rw [lastBlock]; simp [a,t]; omega
  have fa := fx (s:=8) (n:=2*j+1) (by unfold t; omega)
  have fo := fx (s:=7) (n:=2*j+2) (by unfold t; omega)
  rw [show min (t j-1) (t j) = t j-1 by omega] at h
  simp only [List.map_append,fa,fo] at h
  simpa (disch := omega) [after,mid,e',t,List.append_assoc] using h

private theorem secondDelete (j : Nat) : DeleteCyclic (mid j) (low j) := by
  have h := deleteCyclic ([6] ++ a j ++ [5,0,2] ++ b j) [4,3,1]
    (t j-2) (t j-1) (Or.inl (by unfold t; omega))
  have fx {s : Nat} (hz : s≤8) :
      (block s (2*j+1)).map (fun z => if z < t j-2 then z else z-2) = block s (2*j+1) :=
    fixed (fun x hx => by have := inBlock hx; unfold t; split <;> omega)
  have o' : o j = b j ++ [t j-2] := by
    unfold o; rw [lastBlock]; simp [b,t]; omega
  rw [show min (t j-2) (t j-1) = t j-2 by omega] at h
  simp only [List.map_append,fx (s:=7) (by decide),fx (s:=8) (by decide)] at h
  simpa (disch := omega) [low,mid,o',t,List.append_assoc] using h

private theorem thirdDelete (j : Nat) : DeleteCyclic (low j) (endpoint j) := by
  have h := deleteCyclic ([6] ++ a j ++ [5,0,2] ++ b j) [1] 4 3 (Or.inr rfl)
  have fx {s : Nat} (hz : 5≤s) :
      (block s (2*j+1)).map (fun z => if z < min 4 3 then z else z-2) = block (s-2) (2*j+1) := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp; split <;> omega
  simp only [List.map_append,fx (s:=7) (by decide),fx (s:=8) (by decide)] at h
  simpa [low,endpoint,List.append_assoc] using h

/-- Two ordinary insertions, two exchanges and three deletions. -/
theorem sevenMoves (j : Nat) :
    ∃ p q r s u v w x y,
      TPlusStep (linearWord (2*j+4)) p ∧ CyclicEq p q ∧
      TPlusStep q r ∧ CyclicEq r s ∧ XMoveAtZero s u ∧
      CyclicEq u v ∧ XMoveAtZero v w ∧
      DeleteCyclic w x ∧ DeleteCyclic x y ∧ DeleteCyclic y (endpoint j) ∧
      p.length=4*j+11 ∧ q.length=4*j+11 ∧
      r.length=4*j+13 ∧ s.length=4*j+13 ∧ u.length=4*j+13 ∧
      v.length=4*j+13 ∧ w.length=4*j+13 ∧ x.length=4*j+11 ∧
      y.length=4*j+9 ∧ (endpoint j).length=4*j+7 := by
  refine ⟨_,_,_,_,_,_,_,_,_,addOne j,cut [3,2] (old j) (by decide),addTwo j,
    cut (front j) (rear j) (by simp [front]),swap₁ j,
    cut (left j) (right j) (by simp [left]),swap₂ j,
    firstDelete j,secondDelete j,thirdDelete j,?_⟩
  simp [old,front,rear,left,right,after,mid,low,endpoint]; omega

/-- The exact threshold for the first decrease in the positive branch. -/
theorem firstDecreaseIff {k B : Nat} (hk : 2 ≤ k) :
    (∃ q, ReachableBounded B (linearWord (2*k)) q ∧ q.length < 4*k+1) ↔ 4*k+5 ≤ B := by
  constructor
  · rintro ⟨q,p,hq⟩
    exact Referee.firstDescentPeak hk hq p
  · intro hb
    let j := k-2
    obtain ⟨p,q,r,s,u,v,w,x,y,i,c,i',c',ex,c'',ex',d,f,g,
      lp,lq,lr,ls,lu,lv,lw,lx,ly,lz⟩ := sevenMoves j
    rw [show 2*k=2*j+4 by omega]
    refine ⟨endpoint j,?_,by omega⟩
    exact .step _ _ _ (by simp; omega) (.tPlus i)
      (.step _ _ _ (by omega) (.cyclic c)
      (.step _ _ _ (by omega) (.tPlus i')
      (.step _ _ _ (by omega) (.cyclic c')
      (.step _ _ _ (by omega) (.xMove ex)
      (.step _ _ _ (by omega) (.cyclic c'')
      (.step _ _ _ (by omega) (.xMove ex')
        ((boundedDel d (by omega)).trans ((boundedDel f (by omega)).trans (boundedDel g (by omega))))))))))
#print axioms sevenMoves
#print axioms firstDecreaseIff
end PetalDescent.Seven
