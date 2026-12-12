import HardPetal.LinearFamily
import HardPetal.OmegaReductionMoves
namespace PetalDescent
open HardPetal
abbrev block (s n : Nat) := List.range' s n 2
theorem lastBlock (s n : Nat) : block s (n+1)=block s n ++ [s+2*n] := by
  simpa [block,List.range'_succ,Nat.mul_comm] using (List.range'_append (s:=s) (m:=n) (n:=1) (step:=2)).symm
private theorem shiftBlock (s n : Nat) : (block s n).map (gShift 0)=block (s+2) n := by
  apply List.ext_getElem
  · simp
  · intro i h h'; simp [gShift]; omega
private theorem linBlocks (n : Nat) : linearWord n=block 0 (n+1)++block 1 n := by
  apply List.ext_getElem
  · simp; omega
  · intro i h h'; rw [linearWord_getElem]
    by_cases H : i<n+1
    · rw [List.getElem_append_left (by simpa using H),Nat.mod_eq_of_lt (by omega)]; simp [Nat.mul_comm]
    · rw [List.getElem_append_right (by simp <;> omega),Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by simp [linearWord_length] at h; omega)]
      simp; omega
abbrev A (j : Nat) := block 3 (2*j+2)
abbrev B (j : Nat) := block 4 (2*j+2)
abbrev X (j : Nat) := 4*j+7
def pre (j : Nat) := [2]++B j++[X j+1,1]
def post (j : Nat) := [0]++A j++[X j]
def based (j : Nat) := post j ++ pre j
theorem insert (j : Nat) : TPlusStep (linearWord (2*j+3)) (pre j++post j) := by
  refine ⟨2*j+4,0,true,by simp <;> omega,by omega,?_⟩
  rw [linBlocks]; simp only [tPlusAt,List.map_append,shiftBlock,↓reduceIte]
  have hc : 2*j+4=(block (0+2) ((2*j+3)+1)).length := by simp <;> omega
  have g (a b : Word) (d : Nat) (he : d=a.length) : (a++b).take d=a ∧ (a++b).drop d=b := by subst d; simp
  obtain ⟨tg,dg⟩:=g (block 2 (2*j+3+1)) (block 3 (2*j+3)) (2*j+4) hc
  rw [tg,dg]
  have eb : block 2 (2*j+3+1)=[2]++B j++[X j+1] := by
    change 2 :: block 4 ((2*j+2)+1) = _
    rw [lastBlock]; simp [B,X]; omega
  have ob : block 3 (2*j+3)=A j++[X j] := by
    change block 3 ((2*j+2)+1) = _
    rw [lastBlock]; simp [A,X]; omega
  simp [eb,ob,pre,post,List.append_assoc]
theorem baseChange (j : Nat) : CyclicEq (pre j++post j) (based j) :=
  ⟨_,rotPos_append_swap _ _ (Or.inl (by simp [pre]))⟩
private theorem pairs (j : Nat) :
    pairsAtZero (based j) = pairsAdj (A j) ++ [(X j,2)] ++ pairsAdj (B j) ++ [(X j+1,1)] := by
  change pairsAdj (A j ++ [X j] ++ (2::(B j ++ [X j+1,1]))) = _
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [pairsAdj_append_even _ _ (by simp <;> omega)]
  simp only [pairsAdj]; rw [pairsAdj_append_even _ _ (by simp <;> omega)]
  simp [pairsAdj]
private theorem inBlock {s n x : Nat} (h : x∈block s n) : s≤x ∧ x+2≤s+2*n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  simp at hi ⊢; omega
private theorem inRange {j x : Nat} (hx : x∈A j ∨ x∈B j) : 3≤x ∧ x≤4*j+6 := by
  rcases hx with a|a <;> have H:=inBlock a <;> omega
theorem exchange (j : Nat) : XMoveAtZero (based j) ((based j).map (swapMW 1 (X j))) := by
  have size : (based j).length=4*j+9 := by simp [based,pre,post]; omega
  refine ⟨by rw [size]; omega,by rw [size]; omega,1,X j,by dsimp [X]; omega,by rw [size]; dsimp [X]; omega,?_,?_,?_,rfl⟩
  · exact ⟨(X j+1,1),by rw [pairs]; simp,by simp [samePair]⟩
  · exact ⟨(X j,2),by rw [pairs]; simp,by simp [samePair]⟩
  · rintro ⟨u,v⟩ uv
    rw [pairs] at uv
    simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq] at uv
    rcases uv with ((h|⟨rfl,rfl⟩)|h)|⟨rfl,rfl⟩
    · obtain ⟨hu,hv⟩:=mem_pairsAdj_mem' _ _ _ h
      obtain ⟨ua,ub⟩:=inRange (Or.inl hu); obtain ⟨va,vb⟩:=inRange (Or.inl hv)
      simp [validOtherPair,X,ua,ub,va,vb]
    · simp [validOtherPair,samePair]
    · obtain ⟨hu,hv⟩:=mem_pairsAdj_mem' _ _ _ h
      obtain ⟨ua,ub⟩:=inRange (Or.inr hu); obtain ⟨va,vb⟩:=inRange (Or.inr hv)
      simp [validOtherPair,X,ua,ub,va,vb]
    · simp [validOtherPair,samePair]
end PetalDescent
