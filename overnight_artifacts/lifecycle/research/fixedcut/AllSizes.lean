import Ends

/-! Re-derive the list recurrences of BlockPeel. The new induction
uses the two ordinary deletions of Fixed.peel on the anchored word. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega
variable {p : Word}

private theorem prepend_pair (f g : Nat → Word) (n : Nat)
    (h : ∀ i < n, g (i+1) = raised 2 (f i)) :
    ((List.range (n+1)).flatMap g = g 0 ++ raised 2 ((List.range n).flatMap f)) ∧
    ((List.range (n+1)).reverse.flatMap g =
       raised 2 ((List.range n).reverse.flatMap f) ++ g 0) := by
  rw [List.range_succ_eq_map]
  simp only [raised,List.flatMap_cons,List.reverse_cons,← List.map_reverse,
    List.flatMap_append,List.flatMap_map,List.flatMap_nil,List.append_nil,List.map_flatMap]
  exact ⟨congrArg (g 0 ++ ·) (List.flatMap_congr (fun i hi => h i (List.mem_range.mp hi))),
         congrArg (· ++ g 0) (List.flatMap_congr (fun i hi => h i (by simpa using hi)))⟩

private theorem bandU (M n : Nat) (h : 2*n+2 ≤ M) :
    ((List.range (n+1)).flatMap (uPair (M+4)) =
       [1,M+2] ++ raised 2 ((List.range n).flatMap (uPair M))) ∧
    ((List.range (n+1)).reverse.flatMap (uPair (M+4)) =
       raised 2 ((List.range n).reverse.flatMap (uPair M)) ++ [1,M+2]) := by
  exact prepend_pair _ _ _ (by intro i hi; simp [uPair,raised]; omega)

private theorem bandV (M n : Nat) (h : 2*n+2 ≤ M) :
    ((List.range (n+1)).flatMap (vPair (M+4)) =
       [M+3,0] ++ raised 2 ((List.range n).flatMap (vPair M))) ∧
    ((List.range (n+1)).reverse.flatMap (vPair (M+4)) =
       raised 2 ((List.range n).reverse.flatMap (vPair M)) ++ [M+3,0]) := by
  exact prepend_pair _ _ _ (by intro i hi; simp [vPair,raised]; omega)

theorem plus_step (hp : IsPetalWord p) (t : Nat) :
    Down (anchored (2*t+5+2) p (plusTail (t+1)))
      (anchored (2*t+5) p (plusTail t)) := by
  let M := 4*t+7
  let d := 2*t+1
  let A := (List.range t).flatMap (uPair M) ++ [d,d+4,d+2]
  let C := (List.range (t+1)).flatMap (vPair M) ++ [d+1,d+3]
  obtain ⟨P,Q,R,src,odd,tail⟩ := plus_shape t
  obtain ⟨val,len⟩ := tail_valid (plusWord_valid (by omega)) src odd tail
  have hc : plusTail t = A++C := by simp [plusTail,A,C,M,d,List.append_assoc]
  rw [hc] at val len ⊢
  have hl : (A++C).length=M := by simp [plusWord] at len; rw [List.length_append]; unfold M; omega
  let L := raised 2 A ++ [M+3,0] ++ raised 2 C
  have step : plusTail (t+1) = [1,M+2] ++ L := by
    unfold plusTail
    dsimp only
    rw [show 4*(t+1)+7=M+4 by dsimp [M]; omega,(bandU M t (by unfold M; omega)).1,
        (bandV M (t+1) (by unfold M; omega)).1]
    simp +arith [raised,L,A,C,d,List.append_assoc]
  rw [step]
  refine (anchored_cut _ _ _ _).trans ?_
  exact peel hp val hl (by dsimp [M]; omega)

theorem minus_step (hp : IsPetalWord p) (t : Nat) :
    Down (anchored (2*t+6+2) p (minusTail (t+1)))
      (anchored (2*t+6) p (minusTail t)) := by
  let M := 4*t+9
  let d := 2*t+2
  let A := [d+2,d+4,d] ++ (List.range (t+1)).reverse.flatMap (vPair M)
  let C := [d+3,d+1] ++ (List.range (t+1)).reverse.flatMap (uPair M)
  obtain ⟨P,Q,R,src,odd,tail⟩ := minus_shape t
  obtain ⟨val,len⟩ := tail_valid (minusWord_valid (by omega)) src odd tail
  have hc : minusTail t = A++C := by simp [minusTail,A,C,M,d,List.append_assoc]
  rw [hc] at val len ⊢
  have hl : (A++C).length=M := by simp [minusWord] at len; rw [List.length_append]; unfold M; omega
  have step : minusTail (t+1) =
      raised 2 A ++ [M+3,0] ++ raised 2 C ++ [1,M+2] := by
    unfold minusTail
    dsimp only
    rw [show 4*(t+1)+9=M+4 by dsimp [M]; omega,(bandV M (t+1) (by unfold M; omega)).2,
        (bandU M (t+1) (by unfold M; omega)).2]
    simp +arith [raised,A,C,d,List.append_assoc]
  rw [step]
  exact peel hp val hl (by dsimp [M]; omega)

theorem plus_end (hp : IsPetalWord p) (t : Nat) :
    Down (anchored (2*t+5) p (plusTail t)) p := by
  induction t with
  | zero => exact plus_base hp
  | succ t ih =>
    rw [show 2*(t+1)+5=2*t+5+2 by omega]
    exact (plus_step hp t).trans ih

theorem minus_end (hp : IsPetalWord p) (t : Nat) :
    Down (anchored (2*t+6) p (minusTail t)) p := by
  induction t with
  | zero => exact minus_base hp
  | succ t ih =>
    rw [show 2*(t+1)+6=2*t+6+2 by omega]
    exact (minus_step hp t).trans ih

theorem plus_path (hp : IsPetalWord p) (t : Nat) :
    Opening (anchored (2*t+5+10) p (plusWord (t+4))) p := by
  obtain ⟨P,Q,R,src,odd,tail⟩ := plus_shape t
  have hq:=plusWord_valid (show 3≤t+4 by omega)
  have len:=(tail_valid hq src odd tail).2
  simp [plusWord] at len
  exact carry hp hq src odd tail (by omega) (plus_end hp t)

theorem minus_path (hp : IsPetalWord p) (t : Nat) :
    Opening (anchored (2*t+6+10) p (minusWord (t+5))) p := by
  obtain ⟨P,Q,R,src,odd,tail⟩ := minus_shape t
  have hq:=minusWord_valid (show 5≤t+5 by omega)
  have len:=(tail_valid hq src odd tail).2
  simp [minusWord] at len
  exact carry hp hq src odd tail (by omega) (minus_end hp t)

end HardPetal.Fixed
#print axioms HardPetal.Fixed.plus_path
#print axioms HardPetal.Fixed.minus_path
