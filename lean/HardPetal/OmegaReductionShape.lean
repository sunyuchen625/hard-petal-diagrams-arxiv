import HardPetal.OmegaPeel
import HardPetal.OmegaWords
import HardPetal.OmegaReductionMoves

namespace HardPetal.Omega

/-- The consecutive heights beginning at position s spell this block in order. -/
private def Reads (h : Nat → Nat) (s : Nat) (xs : Word) : Prop :=
  (List.range' s xs.length).map h = xs

private theorem reads_nil (h : Nat → Nat) (s : Nat) : Reads h s [] := rfl

private theorem reads_cons {h : Nat → Nat} {s x : Nat} {xs : Word}
    (head : h s = x) (tail : Reads h (s+1) xs) : Reads h s (x :: xs) := by
  simpa [Reads, List.range'_succ, head] using tail

private theorem reads_append {h : Nat → Nat} {s : Nat} {xs ys : Word}
    (a : Reads h s xs) (b : Reads h (s+xs.length) ys) : Reads h s (xs++ys) := by
  unfold Reads at *
  rw [List.length_append, ← List.range'_append_1, List.map_append, a, b]

private theorem length_band (n : Nat) (f g : Nat → Nat) :
    ((List.range n).flatMap (fun i => [f i,g i])).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, Nat.mul_add]

private theorem reads_band {h f g : Nat → Nat} {s n : Nat}
    (each : ∀ i, i < n → h (s+2*i) = f i ∧ h (s+2*i+1) = g i) :
    Reads h s ((List.range n).flatMap (fun i => [f i,g i])) := by
  induction n with
  | zero => exact reads_nil _ _
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    apply reads_append (ih (fun i hi => each i (by omega)))
    rw [length_band]
    exact reads_cons (each n (by omega)).1 (reads_cons (each n (by omega)).2 (reads_nil _ _))

private theorem reverse_range (n : Nat) :
    (List.range n).reverse = (List.range n).map (fun i => n-1-i) := by
  apply List.ext_getElem <;> simp [List.getElem_reverse] <;> omega

private theorem reads_rev_band {h f g : Nat → Nat} {s n : Nat}
    (each : ∀ i, i < n → h (s+2*i) = f (n-1-i) ∧ h (s+2*i+1) = g (n-1-i)) :
    Reads h s ((List.range n).reverse.flatMap (fun i => [f i,g i])) := by
  rw [reverse_range, List.flatMap_map]
  exact reads_band each

private theorem length_rev_band (n : Nat) (f g : Nat → Nat) :
    ((List.range n).reverse.flatMap (fun i => [f i,g i])).length = 2*n := by
  rw [reverse_range, List.flatMap_map]
  exact length_band _ _ _

private def plusP (t : Nat) : Word :=
  let d := 2*t+1
  (List.range t).flatMap (uPair (4*t+7)) ++ [d,d+4,d+2]

private def plusQ (t : Nat) : Word :=
  (List.range (t+1)).flatMap (vPair (4*t+7)) ++ [2*t+1+1]

private def minusP (t : Nat) : Word :=
  let d := 2*t+2
  [d+2,d+4,d] ++ (List.range (t+1)).reverse.flatMap (vPair (4*t+9))

private def minusR (t : Nat) : Word :=
  [2*t+2+1] ++ (List.range (t+1)).reverse.flatMap (uPair (4*t+9))

local macro "shape_lengths" : tactic => `(tactic|
  simp only [List.length_map,List.length_cons,List.length_nil,List.length_append,
    length_band,length_rev_band])

local macro "check_height" : tactic => `(tactic|
  (first | rfl | ((try shape_lengths) <;>
    (first | unfold plusHeight | unfold minusHeight) <;>
    (simp (disch := omega) only [↓ite_eq_left, ↓ite_eq_right]) <;> omega)))

local macro "read_blocks" : tactic => `(tactic|
  repeat' first
    | (apply reads_append)
    | (apply reads_cons; case head => check_height)
    | exact reads_nil _ _
    | (apply reads_band; intro i hi; constructor <;> check_height)
    | (apply reads_rev_band; intro i hi; constructor <;> check_height))

/-- Split the positive-branch word at its low labels, keeping the three high blocks in order. -/
theorem plus_shape (t : Nat) : ∃ P Q R : Word,
    plusWord (t+4) = reductionWord P Q R ∧ Q.length%2=1 ∧ P++Q++R = plusTail t := by
  let R : Word := [2*t+1+3]
  refine ⟨plusP t,plusQ t,R,?_,?_,?_⟩
  · have h : Reads (plusHeight (t+4)) 0 (reductionWord (plusP t) (plusQ t) R) := by
      simp only [reductionWord,plusP,plusQ,R,List.map_append,List.map_flatMap,
        uPair,vPair,List.map_cons,List.map_nil]
      read_blocks
    unfold Reads at h
    have len : (reductionWord (plusP t) (plusQ t) R).length = 4*(t+4)+1 := by
      unfold reductionWord plusP plusQ R uPair vPair
      shape_lengths
      omega
    rw [len] at h
    simpa only [plusWord,List.range_eq_range'] using h
  · unfold plusQ vPair
    shape_lengths
    omega
  · simp [plusP,plusQ,R,plusTail,List.append_assoc]

/-- In the negative branch the bands of high labels are read in decreasing index order. -/
theorem minus_shape (t : Nat) : ∃ P Q R : Word,
    minusWord (t+5) = reductionWord P Q R ∧ Q.length%2=1 ∧ P++Q++R = minusTail t := by
  let Q : Word := [2*t+2+3]
  refine ⟨minusP t,Q,minusR t,?_,by rfl,?_⟩
  · have h : Reads (minusHeight (t+5)) 0 (reductionWord (minusP t) Q (minusR t)) := by
      simp only [reductionWord,minusP,Q,minusR,List.map_append,List.map_flatMap,
        uPair,vPair,List.map_cons,List.map_nil]
      read_blocks
    unfold Reads at h
    have len : (reductionWord (minusP t) Q (minusR t)).length = 4*(t+5)-1 := by
      unfold reductionWord minusP minusR Q uPair vPair
      shape_lengths
      omega
    rw [len] at h
    simpa only [minusWord,List.range_eq_range'] using h
  · simp [minusP,Q,minusR,minusTail,List.append_assoc]

end HardPetal.Omega
