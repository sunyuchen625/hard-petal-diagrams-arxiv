import SignReduction

/-! The small-word input to Theorem 1.3 is proved in the same
equivalence relation as the large witnesses. No knot table is used. -/
namespace HardPetal.MedJM
open HardPetal.Sign HardPetal.Omega PetalSmall

variable {p : Word} {N : ℕ}

theorem singleton (h : IsPetalWord p) (e : p.length=1) : p=[0] := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp e
  have k : x<(x::[]).length := h.mem_lt (by simp)
  simp at k
  rw [k]

theorem smallUnknots : SmallUnknots := by
  intro p h t l
  by_cases k : p.length=1
  · rw [singleton h k]; exact .refl _
  have := h.1
  obtain ⟨q,d,e⟩ := short_step h (by omega) l t
  have r := d.bounded le_rfl
  exact d.trans (smallUnknots q (r.preserves_isPetalWord h)
    (.trans _ _ _ (.symm _ _ (path_same h r)) t) (by omega))
termination_by p => p.length
decreasing_by omega

theorem unknot_threshold (o : N%2=1) :
    (∃ p : Word, IsPetalWord p ∧ p.length=N ∧ Same p [0] ∧
      ¬ReachableBounded N p [0]) ↔ 9≤N :=
  theorem13 smallUnknots o

theorem no_short_nontrivial (h : IsPetalWord p) (k : p.length<5) : Same p [0] := by
  by_cases l : p.length=1
  · rw [singleton h l]; exact .refl _
  have := h.1
  obtain ⟨q,u,w⟩ := start (n:=2) h (by omega)
  have a := u.isPetalWord h
  have e := cyclicEq_length u
  have g : HasModUnitGap q := by
    by_contra z
    have f := (gapFree_iff a).mpr z
    have m := ((List.permutations_perm_permutations' ((List.range 2).map (·+1))).map (0::·)).mem_iff.mp w
    have r := List.all_eq_true.mp three_ok q (List.mem_filter.mpr ⟨m,f⟩)
    contradiction
  obtain ⟨v,s,o,d⟩ := (orbit_admits_deletion_iff a (by omega)).mpr g
  have j := orbit_path a o
  obtain ⟨x,y,b,_,rfl⟩ := o
  have i := orbitWord_length q x y b
  have r := tMinusAtHead_length d
  have z : ReachableNonincreasing p s :=
    .step (.cyclic u) e.ge (j.trans (.step (.tMinus d) (by omega) (.refl _)))
  have t := z.bounded le_rfl
  rw [singleton (t.preserves_isPetalWord h) (by omega)] at t
  exact path_same h t

theorem minimum_five : Minimum (linearWord 2) := by
  have t : Marked (linearWord 2) := by
    exact (checked (p:=[0,2,4,1,3]) (w:=[35,35,70,35,35]) (j:=0) (by decide +kernel))
  refine ⟨linearWord_isPetalWord _,fun q h e => ?_⟩
  by_contra! k
  rw [linearWord_length] at k
  exact excluded t (.trans _ _ _ e (no_short_nontrivial h k))

/-- Moving one weight to an adjacent gap destroys the equations.
Zero weights satisfy the homogeneous equations but fail the nonzero test. -/
theorem weight_controls :
    check [0,2,4,1,3] [35,70,35,35,35] 0=false ∧
    check [0,2,4,1,3] [0,0,0,0,0] 0=false ∧
    check [0,2,4,1,3] [35,35,70,35,35] 5=false := by decide +kernel

end HardPetal.MedJM
#print axioms HardPetal.MedJM.smallUnknots
#print axioms HardPetal.MedJM.unknot_threshold
#print axioms HardPetal.MedJM.minimum_five
