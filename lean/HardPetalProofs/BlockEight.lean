import BlockPrefix

/-! A common eight-label prefix for the two short hosts. The carried
block may have arbitrary odd size. The additional band is even. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

private theorem atPair (a b : Nat) (l r : Word) (e : l.length%2=0) :
    (a,b) ∈ pairsAdj (l++[a,b]++r) := by
  rw [List.append_assoc,pairsAdj_append_even _ _ e]
  simp [pairsAdj]

private theorem shortX (m : Nat) (l r : Word)
    (len : (r++l).length%2=0) (hi : m+4<(r++l).length+1)
    (off : m+2∉r++l)
    (out : ∃ e∈pairsAdj (r++l),samePair e.1 e.2 m (m+4))
    (inn : ∃ e∈pairsAdj (r++l),samePair e.1 e.2 (m+1) (m+3)) :
    ReachableNonincreasing (l++(m+2)::r)
      ((l++(m+2)::r).map (swapMW m (m+3))) := by
  let t := (m+2)::(r++l)
  have e : XMoveAtZero t (t.map (swapMW m (m+3))) := by
    refine ⟨by unfold t; rw [List.length_cons]; omega,
      by unfold t; rw [List.length_cons]; omega,m,m+3,by omega,hi,out,inn,?_,rfl⟩
    rintro ⟨x,y⟩ g
    obtain ⟨a,b⟩ := mem_pairsAdj_mem (r++l) x y g
    have both (u : Nat) (h : u∈r++l) : ¬ (m+2≤u ∧ u≤m+2) :=
      fun k => off ((show u=m+2 by omega) ▸ h)
    simp [validOtherPair,← Bool.decide_and,both x a,both y b]
  have s := rebase_nonincreasing l ((m+2)::r)
  have b := rebase_nonincreasing (((m+2)::r).map (swapMW m (m+3))) (l.map (swapMW m (m+3)))
  exact s.trans (.step (.xMove e) (by simp [t]) (by simpa [t] using b))

private theorem fixed (m h : Nat) (lt : m+4<h) (A : Word) :
    (raised h A).map (swapMW m (m+3)) = raised h A := by
  rw [raised,List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,swapMW]
  repeat (split <;> try omega)

private theorem absent (x h : Nat) (lt : x<h) (A : Word) : x∉raised h A := by
  intro bad
  obtain ⟨_,_,t⟩ := List.mem_map.mp bad
  omega

def short (A B : Word) : Word := [0,6,3,5] ++ raised 8 A ++ [1,4,2,7] ++ raised 8 B
private def ins (A B : Word) : Word :=
  [0,8,3,7] ++ raised 10 A ++ [1,5,6,4,2,9] ++ raised 10 B
private def swap₁ (A B : Word) : Word :=
  [0,8,4,6] ++ raised 10 A ++ [1,5,7,3,2,9] ++ raised 10 B
private def del (A B : Word) : Word :=
  [0,6,2,4] ++ raised 8 A ++ [1,3,5,7] ++ raised 8 B
private def swap₂ (A B : Word) : Word :=
  [0,5,3,4] ++ raised 8 A ++ [1,2,6,7] ++ raised 8 B

private theorem insertion (A B : Word) : TPlusStep (short A B) (ins A B) := by
  have shift (L : Word) : (raised 8 L).map (gShift 5)=raised 10 L := by
    simp [raised,List.map_map,Function.comp_def,gShift]
  let l := [0,6,3,5] ++ raised 8 A ++ [1]
  let r := [4,2,7] ++ raised 8 B
  have k : TPlusStep (l++r) (l.map (gShift 5) ++ [5,6] ++ r.map (gShift 5)) := by
    exact ⟨l.length,5,false,by simp,by simp [l,r]; omega,by simp [tPlusAt]⟩
  unfold l r at k
  simp only [List.map_append,shift] at k
  simpa [short,ins,gShift,List.append_assoc] using k

private theorem firstShort (A B : Word) (o : A.length%2=1) (e : B.length%2=0) :
    ReachableNonincreasing (ins A B) (swap₁ A B) := by
  let l := [0,8,3,7] ++ raised 10 A ++ [1]
  let r := [6,4,2,9] ++ raised 10 B
  have a := atPair 3 7 (r++[0,8]) (raised 10 A++[1]) (by simp [r,raised]; omega)
  have g := shortX 3 l r (by simp [r,l,raised]; omega) (by simp [r,l,raised]; omega)
    (by simp [r,l,absent 5 10 (by decide)])
    ⟨(3,7),by simpa [l,List.append_assoc] using a,rfl⟩
    ⟨(6,4),by simp [r,pairsAdj],rfl⟩
  unfold l r at g
  simp only [List.map_append,List.map_cons,List.map_nil,fixed 3 10 (by decide)] at g
  simpa [ins,swap₁,List.append_assoc,swapMW] using g

private theorem midShort (A B : Word) :
    ReachableNonincreasing (swap₁ A B) (del A B) := by
  have g := delete_pair_nonincreasing ([0,8,4,6] ++ raised 10 A ++ [1,5,7])
    ([9] ++ raised 10 B) 3 2 (by decide)
  simp (disch := decide) only [List.map_append,List.map_cons,List.map_nil,lower_raised] at g
  simpa [swap₁,del,List.append_assoc] using g

private theorem secondShort (A B : Word) (o : A.length%2=1) (e : B.length%2=0) :
    ReachableNonincreasing (del A B) (swap₂ A B) := by
  let l := [0,6,2]
  let r := raised 8 A ++ [1,3,5,7] ++ raised 8 B
  have a := atPair 6 2 (r++[0]) [] (by simp [r,raised]; omega)
  have b := atPair 3 5 (raised 8 A ++ [1]) ([7] ++ raised 8 B ++ l) (by simp [raised]; omega)
  have g := shortX 2 l r (by simp [r,l,raised]; omega) (by simp [r,l,raised]; omega)
    (by simp [r,l,absent 4 8 (by decide)])
    ⟨(6,2),by simpa [l,List.append_assoc] using a,rfl⟩
    ⟨(3,5),by simpa [r,List.append_assoc] using b,rfl⟩
  unfold l r at g
  simp only [List.map_append,List.map_cons,List.map_nil,fixed 2 8 (by decide)] at g
  simpa [del,swap₂,List.append_assoc,swapMW] using g

private theorem lastShort (A B : Word) :
    ReachableNonincreasing (swap₂ A B) (A++B) := by
  have a := delete_pair_nonincreasing [0,5] (raised 8 A ++ [1,2,6,7] ++ raised 8 B)
    3 4 (by decide)
  have b := delete_pair_nonincreasing ([0,3] ++ raised 6 A) ([4,5] ++ raised 6 B)
    1 2 (by decide)
  have c := delete_pair_nonincreasing [] (raised 4 A ++ [2,3] ++ raised 4 B)
    0 1 (by decide)
  have d := delete_pair_nonincreasing (raised 2 A) (raised 2 B) 0 1 (by decide)
  simp (disch := decide) only [List.map_append,List.map_cons,lower_raised,
    List.append_assoc,List.cons_append,List.nil_append] at a b c d
  simpa [swap₂,raised,List.append_assoc] using a.trans (b.trans (c.trans d))

theorem shortCarry (A B : Word) (o : A.length%2=1) (e : B.length%2=0) :
    once (short A B) (A++B) := by
  refine ReachableWithInsertions.insert (by omega) (.refl _) (insertion A B) (.finish ?_ ?_)
  · simp [ins,short,raised]; omega
  · exact (firstShort A B o e).trans ((midShort A B).trans
      ((secondShort A B o e).trans (lastShort A B)))

end HardPetal.Block
#print axioms HardPetal.Block.shortCarry
