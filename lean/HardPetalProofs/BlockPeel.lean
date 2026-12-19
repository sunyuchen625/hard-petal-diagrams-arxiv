import BlockPrefix

/-! Uniform removal of the two extreme pairs with a marked survivor. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

theorem inflated_range (hp : IsPetalWord p) (hq : IsPetalWord q) (hz : z<q.length) :
    ∀ x ∈ inflate z p q, x < p.length+q.length-1 := by
  intro x hx
  obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hx
  have := hq.mem_lt hy
  have := hp.2.1
  unfold image at mem
  split at mem
  · simp at mem; omega
  split at mem
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have := hp.mem_lt hi
    omega
  simp at mem; omega

theorem strip {A C : Word} (len : (A++C).length=N)
    (lt : ∀ x ∈ A++C, x<N) (unit : (a=0 ∧ b=N+1) ∨ (b=0 ∧ a=N+1)) :
    ReachableNonincreasing (raised 1 A ++ [a,b] ++ raised 1 C) (A++C) := by
  have s := stripExtremes_nonincreasing (raised 1 A) (raised 1 C) a b
    (by simpa [raised,← len] using unit)
    (by
      intro x hx
      rw [raised,raised,← List.map_append] at hx ⊢
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have := lt j hj
      rw [List.length_map]
      omega)
  simpa [raised,List.map_map,Function.comp_def] using s

theorem stripBoth {A C : Word} (len : (A++C).length=N)
    (lt : ∀ x ∈ A++C, x<N) :
    ReachableNonincreasing (raised 2 A ++ [N+3,0] ++ raised 2 C ++ [1,N+2]) (A++C) := by
  have first := strip (A:=raised 1 A) (C:=raised 1 C ++ [0,N+1]) (N:=N+2)
    (a:=N+3) (b:=0) (by simp [raised]; simp at len; omega) (by
      intro x hx
      simp only [raised,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hx
      rcases hx with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | rfl | rfl
      · have := lt j (List.mem_append_left _ hj); omega
      · have := lt j (List.mem_append_right _ hj); omega
      · omega
      · omega) (Or.inr ⟨rfl,rfl⟩)
  have last := strip (A:=A++C) (C:=[]) (N:=N) (a:=0) (b:=N+1)
    (by simpa using len) (by simpa using lt) (Or.inl ⟨rfl,rfl⟩)
  simp [raised,List.append_assoc,List.map_map,Function.comp_def] at first last ⊢
  exact first.trans last

theorem band_step (hp : IsPetalWord p) {A C : Word}
    (hq : IsPetalWord (A++C)) (hl : (A++C).length=N) (hz : z<N) :
    ReachableNonincreasing (inflate (z+2) p
      (raised 2 A ++ [N+3,0] ++ raised 2 C ++ [1,N+2])) (inflate z p (A++C)) := by
  have hi : z<(A++C).length := by omega
  have len := size hq hi p
  have lt := inflated_range hp hq hi
  rw [hl,cat] at len lt
  have lo : inflate (z+2) p [N+3,0]=[p.length+N-1+3,0] := by
    have := hp.2.1
    simp [inflate,image,show ¬N+3<z+2 by omega,show N+3≠z+2 by omega]; omega
  have hi' : inflate (z+2) p [1,N+2]=[1,p.length+N-1+2] := by
    have := hp.2.1
    simp [inflate,image,show ¬N<z by omega,show N≠z by omega]; omega
  simp only [cat,lo,hi',inflate_raised _ _ _ _ hp.2.1]
  exact stripBoth len lt

private theorem band (f g : Nat → Word) (n : Nat)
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
  exact band _ _ _ (by intro i hi; simp [uPair,raised]; omega)

private theorem bandV (M n : Nat) (h : 2*n+2 ≤ M) :
    ((List.range (n+1)).flatMap (vPair (M+4)) =
       [M+3,0] ++ raised 2 ((List.range n).flatMap (vPair M))) ∧
    ((List.range (n+1)).reverse.flatMap (vPair (M+4)) =
       raised 2 ((List.range n).reverse.flatMap (vPair M)) ++ [M+3,0]) := by
  exact band _ _ _ (by intro i hi; simp [vPair,raised]; omega)

theorem plus_step (hp : IsPetalWord p) (t : Nat) :
    ReachableNonincreasing (inflate (2*t+5+2) p (plusTail (t+1)))
      (inflate (2*t+5) p (plusTail t)) := by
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
  rw [step,cat]
  refine (rebase_nonincreasing _ _).trans ?_
  rw [← cat]
  exact band_step hp val hl (by dsimp [M]; omega)

theorem minus_step (hp : IsPetalWord p) (t : Nat) :
    ReachableNonincreasing (inflate (2*t+6+2) p (minusTail (t+1)))
      (inflate (2*t+6) p (minusTail t)) := by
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
  exact band_step hp val hl (by dsimp [M]; omega)
end HardPetal.Block
