import HardPetal.OmegaLowDeletions

namespace HardPetal.Omega

private theorem membership_after_even (a b : Nat) (l r : Word) (he : l.length % 2 = 0) :
    (a,b) ∈ pairsAdj (l ++ a :: b :: r) := by
  rw [pairsAdj_append_even l _ he]
  simp [pairsAdj]

/-- At a singleton exchange interval the unpaired basepoint is its only height. -/
private theorem singleton_exchange (m : Nat) (t : Word)
    (hodd : (t.length + 1) % 2 = 1) (hN : m + 4 < t.length + 1)
    (outside : m+2 ∉ t)
    (outer : ∃ uv ∈ pairsAdj t, samePair uv.1 uv.2 m (m+4) = true)
    (inner : ∃ uv ∈ pairsAdj t, samePair uv.1 uv.2 (m+1) (m+3) = true) :
    XMoveAtZero ((m+2)::t) (((m+2)::t).map (swapMW m (m+3))) := by
  refine ⟨hodd, by simp; omega, m, m+3, by omega, hN, outer, inner, ?_, rfl⟩
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := mem_pairsAdj_mem t a b hab
  have ha' : a ≠ m+2 := fun eq => outside (eq ▸ ha)
  have hb' : b ≠ m+2 := fun eq => outside (eq ▸ hb)
  have off (x : Nat) (hx : x ≠ m+2) : ¬ (m+2 ≤ x ∧ x ≤ m+2) := by omega
  simp [validOtherPair, ← Bool.decide_and, off a ha', off b hb']

private theorem insert_at_gap (l r : Word) (hm : 6 ≤ l.length + r.length) :
    TPlusStep (l ++ r) (l.map (gShift 6) ++ [6,7] ++ r.map (gShift 6)) := by
  refine ⟨l.length,6,false,by simp,by simpa using hm,?_⟩
  simp [tPlusAt]

private theorem exchange_at_cut {m w : Nat} (l r : Word)
    (hx : XMoveAtZero (r++l) ((r++l).map (swapMW m w))) :
    ReachableNonincreasing (l++r) ((l++r).map (swapMW m w)) := by
  have cut := rebase_nonincreasing l r
  have back := rebase_nonincreasing (r.map (swapMW m w)) (l.map (swapMW m w))
  exact cut.trans (.step (.xMove hx) (by simp) (by simpa using back))

-- High entries pass through both low-height exchanges unchanged.
private theorem swap_high (m h : Nat) (hh : m+4 < h) (p : Word) :
    (raised h p).map (swapMW m (m+3)) = raised h p := by
  simp only [raised, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, swapMW]
  repeat (split <;> try omega)

private theorem insert_high (p : Word) :
    (raised 10 p).map (gShift 6) = raised 12 p := by
  simp only [raised, List.map_map]
  apply List.map_congr_left
  intro x _
  simp [Function.comp, gShift]

private def inserted (P Q R : Word) : Word :=
  [0] ++ raised 12 P ++ [1,9,4,8] ++ raised 12 Q ++ [2,6,7,5,3,10] ++ raised 12 R ++ [11]

private def exchanged (P Q R : Word) : Word :=
  [0] ++ raised 12 P ++ [1,9,5,7] ++ raised 12 Q ++ [2,6,8,4,3,10] ++ raised 12 R ++ [11]

private def shortened (P Q R : Word) : Word :=
  [0] ++ raised 10 P ++ [1,7,3,5] ++ raised 10 Q ++ [2,4,6,8] ++ raised 10 R ++ [9]

private theorem first_insert (P Q R : Word) :
    TPlusStep (reductionWord P Q R) (inserted P Q R) := by
  have h := insert_at_gap
    ([0] ++ raised 10 P ++ [1,7,4,6] ++ raised 10 Q ++ [2]) ([5,3,8] ++ raised 10 R ++ [9])
    (by simp [raised]; omega)
  simp only [List.map_append, List.map_cons, List.map_nil, insert_high] at h
  simpa [reductionWord, inserted, raised, gShift, List.append_assoc] using h

private theorem below_raised (x h : Nat) (hx : x < h) (p : Word) : x ∉ raised h p := by
  intro hmem
  obtain ⟨_, _, hval⟩ := List.mem_map.mp hmem
  omega

private theorem first_exchange (P Q R : Word) (ho : (reductionWord P Q R).length % 2 = 1)
    (hQ : Q.length % 2 = 1) :
    ReachableNonincreasing (inserted P Q R) (exchanged P Q R) := by
  let t := [7,5,3,10] ++ raised 12 R ++ [11,0] ++ raised 12 P ++ [1,9,4,8] ++ raised 12 Q ++ [2]
  simp [reductionWord] at ho
  have odd : (t.length + 1) % 2 = 1 := by simp [t,raised]; omega
  have enough : 4 + 4 < t.length + 1 := by simp [t,raised]; omega
  have absent : 4+2 ∉ t := by
    simp [t, below_raised 6 12 (by decide)]
  have outerMem := membership_after_even 4 8
    ([7,5,3,10] ++ raised 12 R ++ [11,0] ++ raised 12 P ++ [1,9]) (raised 12 Q ++ [2])
    (by simp [raised]; omega)
  have outer : (4,8) ∈ pairsAdj t := by
    simpa only [t, List.append_assoc, List.cons_append, List.nil_append] using outerMem
  have inner : (7,5) ∈ pairsAdj t := by simp [t, List.append_assoc, pairsAdj]
  have hx := singleton_exchange 4 t odd enough absent ⟨(4,8),outer,rfl⟩ ⟨(7,5),inner,rfl⟩
  have path := exchange_at_cut (m:=4) (w:=7)
    ([0] ++ raised 12 P ++ [1,9,4,8] ++ raised 12 Q ++ [2])
    ([6,7,5,3,10] ++ raised 12 R ++ [11])
    (by simpa only [t, List.append_assoc, List.cons_append, List.nil_append] using hx)
  simp only [List.map_append, List.map_cons, List.map_nil, swap_high 4 12 (by decide)] at path
  simpa [inserted, exchanged, swapMW, List.append_assoc] using path

private theorem middle_delete (P Q R : Word) :
    ReachableNonincreasing (exchanged P Q R) (shortened P Q R) := by
  have path := delete_pair_nonincreasing
    ([0] ++ raised 12 P ++ [1,9,5,7] ++ raised 12 Q ++ [2,6,8])
    ([10] ++ raised 12 R ++ [11]) 4 3 (by decide)
  simp (disch := decide) only [List.map_append, List.map_cons, List.map_nil, lower_raised] at path
  simpa [exchanged, shortened, List.append_assoc] using path

private theorem second_exchange (P Q R : Word) (ho : (reductionWord P Q R).length % 2 = 1)
    (hQ : Q.length % 2 = 1) :
    ReachableNonincreasing (shortened P Q R)
      ([0] ++ raised 10 P ++ [1,6,4,5] ++ raised 10 Q ++ [2,3,7,8] ++ raised 10 R ++ [9]) := by
  let t := raised 10 Q ++ [2,4,6,8] ++ raised 10 R ++ [9,0] ++ raised 10 P ++ [1,7,3]
  simp [reductionWord] at ho
  have odd : (t.length + 1) % 2 = 1 := by simp [t,raised]; omega
  have enough : 3 + 4 < t.length + 1 := by simp [t,raised]; omega
  have absent : 3+2 ∉ t := by simp [t, below_raised 5 10 (by decide)]
  have outerMem := membership_after_even 7 3
    (raised 10 Q ++ [2,4,6,8] ++ raised 10 R ++ [9,0] ++ raised 10 P ++ [1]) []
    (by simp [raised]; omega)
  have outer : (7,3) ∈ pairsAdj t := by
    simpa only [t, List.append_assoc, List.cons_append, List.nil_append] using outerMem
  have innerMem := membership_after_even 4 6 (raised 10 Q ++ [2])
    ([8] ++ raised 10 R ++ [9,0] ++ raised 10 P ++ [1,7,3]) (by simp [raised]; omega)
  have inner : (4,6) ∈ pairsAdj t := by
    simpa only [t, List.append_assoc, List.cons_append, List.nil_append] using innerMem
  have hx := singleton_exchange 3 t odd enough absent ⟨(7,3),outer,rfl⟩ ⟨(4,6),inner,rfl⟩
  have path := exchange_at_cut (m:=3) (w:=6)
    ([0] ++ raised 10 P ++ [1,7,3]) ([5] ++ raised 10 Q ++ [2,4,6,8] ++ raised 10 R ++ [9])
    (by simpa only [t, List.append_assoc, List.cons_append, List.nil_append] using hx)
  simp only [List.map_append, List.map_cons, List.map_nil, swap_high 3 10 (by decide)] at path
  simpa [shortened, swapMW, List.append_assoc] using path

/-- The common low-height part of both reductions. The two exchanges use the
even arc based at the inserted 6 and the surviving 5 respectively. -/
theorem reduction_prefix_one (P Q R : Word) (hQ : Q.length % 2 = 1)
    (ho : (reductionWord P Q R).length % 2 = 1) :
    ReachableWithInsertions ((reductionWord P Q R).length + 2) 1
      (reductionWord P Q R) (P ++ Q ++ R) := by
  refine .insert (by omega) (.refl _) (first_insert P Q R) (.finish ?_ ?_)
  · simp [reductionWord, inserted, raised]; omega
  · exact (first_exchange P Q R ho hQ).trans <| (middle_delete P Q R).trans <|
      (second_exchange P Q R ho hQ).trans (low_deletions P Q R)

theorem reduction_prefix (P Q R : Word) (hQ : Q.length % 2 = 1)
    (ho : (reductionWord P Q R).length % 2 = 1) :
    ReachableBounded ((reductionWord P Q R).length + 2) (reductionWord P Q R) (P ++ Q ++ R) :=
  (reduction_prefix_one P Q R hQ ho).bounded

end HardPetal.Omega
