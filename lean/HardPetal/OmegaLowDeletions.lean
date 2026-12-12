import HardPetal.OmegaReductionMoves

namespace HardPetal.Omega

abbrev raised (h : Nat) (p : Word) : Word := p.map (·+h)

theorem lower_raised (h x y : Nat) (p : Word) (hh : 2 ≤ h) (hm : min x y ≤ h) :
    (raised h p).map (fun z => if z < min x y then z else z-2) = raised (h-2) p := by
  simp only [raised, List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, ite_eq_right (by omega : ¬ z+h < min x y)]
  omega

theorem low_deletions (P Q R : Word) :
    ReachableNonincreasing ([0] ++ P.map (·+10) ++ [1,6,4,5] ++ Q.map (·+10) ++
      [2,3,7,8] ++ R.map (·+10) ++ [9]) (P++Q++R) := by
  have h₁ := delete_pair_nonincreasing ([0] ++ raised 10 P ++ [1,6])
    (raised 10 Q ++ [2,3,7,8] ++ raised 10 R ++ [9]) 4 5 (by decide)
  have h₂ := delete_pair_nonincreasing ([0] ++ raised 8 P ++ [1,4] ++ raised 8 Q)
    ([5,6] ++ raised 8 R ++ [7]) 2 3 (by decide)
  have h₃ := delete_pair_nonincreasing ([0] ++ raised 6 P)
    (raised 6 Q ++ [3,4] ++ raised 6 R ++ [5]) 1 2 (by decide)
  have h₄ := delete_pair_nonincreasing ([0] ++ raised 4 P ++ raised 4 Q)
    (raised 4 R ++ [3]) 1 2 (by decide)
  have rot := rebase_nonincreasing ([0] ++ raised 2 P ++ raised 2 Q ++ raised 2 R) [1]
  have h₅ := delete_pair_nonincreasing [] (raised 2 P ++ raised 2 Q ++ raised 2 R) 1 0
    (by decide)
  simp (disch := decide) only [List.map_append, List.map_cons, List.map_nil, lower_raised,
    List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ h₄ rot h₅
  simpa [raised, List.append_assoc] using h₁.trans (h₂.trans (h₃.trans (h₄.trans (rot.trans h₅))))

end HardPetal.Omega
