import HardPetal.OmegaReductionMoves

namespace HardPetal.Omega

def uPair (M i : Nat) : Word := [2*i+1, M-2-2*i]
def vPair (M i : Nat) : Word := [M-1-2*i, 2*i]

/-- Residual word on 4t+7 petals for k=t+4 in the positive branch. -/
def plusTail (t : Nat) : Word :=
  let M := 4*t+7
  let d := 2*t+1
  (List.range t).flatMap (uPair M) ++ [d,d+4,d+2] ++
    (List.range (t+1)).flatMap (vPair M) ++ [d+1,d+3]

/-- Residual word on 4t+9 petals for k=t+5 in the negative branch. -/
def minusTail (t : Nat) : Word :=
  let M := 4*t+9
  let d := 2*t+2
  [d+2,d+4,d] ++ (List.range (t+1)).reverse.flatMap (vPair M) ++
    [d+3,d+1] ++ (List.range (t+1)).reverse.flatMap (uPair M)

private theorem peelTwo {n : Nat} (A C : Word) (hlen : (A++C).length=n)
    (hrange : ∀ x ∈ A++C, x<n) :
    ReachableNonincreasing (A.map (·+2) ++ [n+3,0] ++ C.map (·+2) ++ [1,n+2]) (A++C) := by
  have hlen' : A.length + C.length = n := by simpa using hlen
  have h₁ := stripExtremes_nonincreasing (A.map (·+2)) (C.map (·+2) ++ [1,n+2]) (n+3) 0
    (Or.inr ⟨rfl,by simp; omega⟩) (by
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩ | rfl | rfl
      · have := hrange y (List.mem_append_left _ hy)
        simp; omega
      · have := hrange y (List.mem_append_right _ hy)
        simp; omega
      · simp; omega
      · simp; omega)
  have h₂ := stripExtremes_nonincreasing ((A++C).map (·+1)) [] 0 (n+1)
    (Or.inl ⟨rfl,by simp; omega⟩) (by
      intro x hx
      simp only [List.append_nil,List.mem_map] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      have := hrange y hy
      simp; omega)
  simp [List.map_append,List.map_map,Function.comp_def,List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

private theorem growBand (f g : Nat → Word) (n : Nat)
    (h : ∀ i < n, g (i+1) = (f i).map (·+2)) :
    ((List.range (n+1)).flatMap g = g 0 ++ ((List.range n).flatMap f).map (·+2)) ∧
    ((List.range (n+1)).reverse.flatMap g = ((List.range n).reverse.flatMap f).map (·+2) ++ g 0) := by
  have replace (L : List Nat) (hL : ∀ i ∈ L, i<n) :
      L.flatMap (fun i => g (i+1)) = L.flatMap (fun i => (f i).map (·+2)) := by
    induction L with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a (hL a (by simp)), ih (by intro i hi; exact hL i (by simp [hi]))]
  rw [List.range_succ_eq_map]
  simp only [List.flatMap_cons, List.flatMap_map, List.map_flatMap, List.reverse_cons,
    List.flatMap_append, ←List.map_reverse, List.flatMap_nil, List.append_nil]
  exact ⟨congrArg _ (replace (List.range n) (by simp)), congrArg (· ++ g 0) (replace (List.range n).reverse (by simp))⟩

private theorem shiftU {M i : Nat} (h : 2*i+2 ≤ M) :
    uPair (M+4) (i+1) = (uPair M i).map (·+2) := by
  simp [uPair]
  omega

private theorem shiftV {M i : Nat} (h : 2*i+1 ≤ M) :
    vPair (M+4) (i+1) = (vPair M i).map (·+2) := by
  simp [vPair]
  omega

private theorem lenBand (L : List Nat) (f : Nat → Word) (hf : ∀ i, (f i).length=2) :
    (L.flatMap f).length = 2*L.length := by
  induction L with
  | nil => rfl
  | cons a l ih => simp [ih,hf]; omega


private theorem lt_uBand {L : List Nat} {M : Nat} (h : ∀ i ∈ L, 2*i+1 < M)
    {x : Nat} (hx : x ∈ L.flatMap (uPair M)) : x<M := by
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  have := h i hi
  simp only [uPair,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

private theorem lt_vBand {L : List Nat} {M : Nat} (h : ∀ i ∈ L, 2*i < M)
    {x : Nat} (hx : x ∈ L.flatMap (vPair M)) : x<M := by
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  have := h i hi
  simp only [vPair,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

private theorem plusTail_length (t : Nat) : (plusTail t).length = 4*t+7 := by
  simp [plusTail, lenBand _ (uPair _) (fun _ => rfl), lenBand _ (vPair _) (fun _ => rfl)]
  omega

theorem plusTail_nonincreasing (t : Nat) : ReachableNonincreasing (plusTail t) [0] := by
  induction t with
  | zero =>
    apply ReachableNonincreasing.of_transcript [.rot,.cyc 3,.tMinus,.cyc 4,.tMinus,.tMinus]
    decide
  | succ t ih =>
    let M := 4*t+7
    let d := 2*t+1
    let A := (List.range t).flatMap (uPair M) ++ [d,d+4,d+2]
    let C := (List.range (t+1)).flatMap (vPair M) ++ [d+1,d+3]
    have hc : plusTail t = A++C := by simp [plusTail,A,C,M,d,List.append_assoc]
    have hlen : (A++C).length=M := hc ▸ plusTail_length t
    have hd := peelTwo A C hlen (by
      intro x hx
      simp only [A,C,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with (h | h | h | h) | h | h | h
      · exact lt_uBand (by intro i hi; simp at hi; dsimp [M]; omega) h
      · dsimp [M,d] at *; omega
      · dsimp [M,d] at *; omega
      · dsimp [M,d] at *; omega
      · exact lt_vBand (by intro i hi; simp at hi; dsimp [M]; omega) h
      · dsimp [M,d] at *; omega
      · dsimp [M,d] at *; omega)
    let rest := A.map (·+2) ++ [M+3,0] ++ C.map (·+2)
    have step : plusTail (t+1) = [1,M+2] ++ rest := by
      have hu := (growBand _ _ t (fun _ _ => shiftU (M := M) (by dsimp [M]; omega))).1
      have hv := (growBand _ _ (t+1) (fun _ _ => shiftV (M := M) (by dsimp [M]; omega))).1
      unfold plusTail
      dsimp only
      rw [show 4*(t+1)+7=M+4 by dsimp [M]; omega, hu,hv]
      simp +arith [uPair,vPair,A,C,d,rest,List.map_append,List.append_assoc]
    have shift := rebase_nonincreasing [1,M+2] rest
    rw [step]
    exact shift.trans (hd.trans (hc ▸ ih))

private theorem minusTail_length (t : Nat) : (minusTail t).length = 4*t+9 := by
  simp [minusTail, lenBand _ (uPair _) (fun _ => rfl), lenBand _ (vPair _) (fun _ => rfl)]
  omega

theorem minusTail_nonincreasing (t : Nat) : ReachableNonincreasing (minusTail t) [0] := by
  induction t with
  | zero =>
    apply ReachableNonincreasing.of_transcript
      [.rot,.cyc 3,.tMinus,.rot,.cyc 2,.tMinus,.cyc 4,.tMinus,.cyc 1,.tMinus]
    decide
  | succ t ih =>
    let M := 4*t+9
    let d := 2*t+2
    let A := [d+2,d+4,d] ++ (List.range (t+1)).reverse.flatMap (vPair M)
    let C := [d+3,d+1] ++ (List.range (t+1)).reverse.flatMap (uPair M)
    have hc : minusTail t = A++C := by simp [minusTail,A,C,M,d,List.append_assoc]
    have hlen : (A++C).length=M := hc ▸ minusTail_length t
    have hd := peelTwo A C hlen (by
      intro x hx
      simp only [A,C,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with ((h | h | h) | h) | (h | h) | h
      · dsimp [M,d] at *; omega
      · dsimp [M,d] at *; omega
      · dsimp [M,d] at *; omega
      · exact lt_vBand (by intro i hi; simp at hi; dsimp [M]; omega) h
      · dsimp [M,d] at *; omega
      · dsimp [M,d] at *; omega
      · exact lt_uBand (by intro i hi; simp at hi; dsimp [M]; omega) h)
    have step : minusTail (t+1) = A.map (·+2) ++ [M+3,0] ++ C.map (·+2) ++ [1,M+2] := by
      have hu := (growBand _ _ (t+1) (fun _ _ => shiftU (M := M) (by dsimp [M]; omega))).2
      have hv := (growBand _ _ (t+1) (fun _ _ => shiftV (M := M) (by dsimp [M]; omega))).2
      unfold minusTail
      dsimp only
      rw [show 4*(t+1)+9=M+4 by dsimp [M]; omega,hv,hu]
      simp +arith [uPair,vPair,A,C,d,List.append_assoc]
    rw [step]
    exact hd.trans (hc ▸ ih)

theorem plusTail_reduces (t : Nat) : ReachableBounded (4*t+7) (plusTail t) [0] :=
  (plusTail_nonincreasing t).bounded (Nat.le_of_eq (plusTail_length t))

theorem minusTail_reduces (t : Nat) : ReachableBounded (4*t+9) (minusTail t) [0] :=
  (minusTail_nonincreasing t).bounded (Nat.le_of_eq (minusTail_length t))

end HardPetal.Omega
