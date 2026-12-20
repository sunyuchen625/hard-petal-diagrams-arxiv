import HardPetal.Moves
import HardPetal.Lanes.Nine
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-! SmallCounts -/
namespace PetalSmall
open HardPetal
def words (n : Nat) := ((List.range n).map (·+1)).permutations.map (0::·)
theorem enumerates (p : Word) (n : Nat) : p∈words n ↔ ∃q,p=0::q ∧ q.Perm ((List.range n).map (·+1)) := by
  simp only [words,List.mem_map,List.mem_permutations]; constructor
  · rintro ⟨q,h,e⟩; exact ⟨q,e.symm,h⟩
  · rintro ⟨q,e,h⟩; exact ⟨q,h,e.symm⟩
def gapFree (p : Word) : Bool :=
  (adjPairs p).all fun (a,b) => !((a+1)%p.length==b || (b+1)%p.length==a)
def noExchange (p : Word) : Bool :=
  (List.range p.length).all fun h=>
    let w:=p.map (fun z=>(z+h)%p.length)
    (List.range p.length).all fun j=> !hasXMoveAtZeroB (rotPos j w) && !hasXMoveAtZeroB (rotPos j (symWord w))
def tally (n : Nat) :=
  let all:=words n; let clear:=all.filter gapFree
  (all.length,clear.length,(clear.filter noExchange).length)
set_option maxRecDepth 100000
-- The structural enumeration reduces in the kernel. The library proof that
-- it is a permutation of the original list preserves both filters.
private def structuralTally (n : Nat) :=
  let all := ((List.range n).map (·+1)).permutations'.map (0::·)
  let clear := all.filter gapFree
  (all.length, clear.length, (clear.filter noExchange).length)

private theorem structural_eq (n : Nat) : tally n = structuralTally n := by
  have h := (List.permutations_perm_permutations' ((List.range n).map (·+1))).map (0::·)
  exact Prod.ext h.length_eq (Prod.ext (h.filter gapFree).length_eq
    ((h.filter gapFree).filter noExchange).length_eq)

theorem counts5 : tally 4=(24,2,2) := by
  rw [structural_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem counts7 : tally 6=(720,46,46) := by
  rw [structural_eq]; decide +kernel


-- Generate each bucket by inserting 3, then 2, then 1 into a permutation
-- of [4,5,6,7,8].  Each seed accounts for 6*7*8 words; their disjoint
-- concatenation is exactly the structural enumeration above.
private def seeds : List Word := [4,5,6,7,8].permutations'
private def bucket (s : Word) : List Word :=
  (((List.permutations'Aux 3 s).flatMap (List.permutations'Aux 2)).flatMap
    (List.permutations'Aux 1)).map (0::·)
private def scores (l : List Word) :=
  let clear := l.filter gapFree
  (l.length, clear.length, (clear.filter noExchange).length)

-- The two columns are candidate counts. Each entry is checked in the kernel.
private def rows : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (4, 4), (4, 4), (6, 6), (4, 3), (3, 2), (0, 0), (15, 13),
  (20, 20), (15, 12), (38, 33), (3, 3), (3, 3), (48, 44), (20, 16), (48, 40), (48, 48),
  (4, 4), (4, 4), (3, 3), (3, 3), (38, 31), (15, 11), (48, 40), (15, 12), (3, 2),
  (12, 8), (15, 12), (48, 31), (4, 4), (15, 15), (3, 3), (0, 0), (20, 16), (48, 44),
  (96, 70), (48, 36), (15, 11), (15, 12), (15, 12), (15, 13), (96, 80), (48, 37), (48, 31),
  (97, 89), (38, 33), (38, 31), (96, 70), (97, 63), (20, 20), (48, 40), (4, 4), (15, 15),
  (20, 16), (20, 20), (48, 37), (20, 16), (15, 12), (4, 3), (4, 3), (15, 12), (20, 16),
  (48, 37), (20, 20), (20, 16), (15, 15), (4, 4), (48, 40), (20, 20), (97, 63), (96, 70),
  (38, 31), (38, 33), (97, 89), (48, 31), (48, 37), (96, 80), (15, 13), (15, 12), (15, 12),
  (15, 11), (48, 36), (96, 70), (48, 44), (20, 16), (0, 0), (3, 3), (15, 15), (4, 4),
  (48, 31), (15, 12), (12, 8), (3, 2), (15, 12), (48, 40), (15, 11), (38, 31), (3, 3),
  (3, 3), (4, 4), (4, 4), (48, 48), (48, 40), (20, 16), (48, 44), (3, 3), (3, 3),
  (38, 33), (15, 12), (20, 20), (15, 13), (0, 0), (3, 2), (4, 3), (6, 6), (4, 4),
  (4, 4), (0, 0), (0, 0)]

private def add (x y : ℕ × ℕ × ℕ) := (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)
private def expected := rows.map (fun c => (336,c))

private theorem scores_flat (l : List Word) :
    scores (l.flatMap bucket) = (l.map (scores ∘ bucket)).foldr add (0,0,0) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, ←ih]
    simp [scores,add,List.filter_append]

private theorem combine
    (h : ∀ i : Fin 120, scores (bucket seeds[i.val]!) = expected[i.val]!) :
    tally 8 = (40320,3106,2530) := by
  have eq : seeds.map (scores ∘ bucket) = expected := by
    have a : seeds.length = 120 := by decide +kernel
    have b' : expected.length = 120 := by decide +kernel
    apply List.ext_getElem
    · rw [List.length_map,a,b']
    · intro i hi hj
      rw [List.getElem_map]
      have hi' : i < seeds.length := by simpa using hi
      have t := h ⟨i,by omega⟩
      change scores (bucket seeds[i]!) = expected[i]! at t
      rw [getElem!_pos _ i hi',getElem!_pos _ i hj] at t
      exact t
  rw [structural_eq]
  change scores ([1,2,3,4,5,6,7,8].permutations'.map (0::·)) = _
  have decomp : [1,2,3,4,5,6,7,8].permutations'.map (0::·) = seeds.flatMap bucket := by
    change (((seeds.flatMap (List.permutations'Aux 3)).flatMap
      (List.permutations'Aux 2)).flatMap (List.permutations'Aux 1)).map (0::·) = _
    unfold bucket
    simp only [List.flatMap_assoc,List.map_flatMap]
  rw [decomp,scores_flat,eq]
  decide +kernel

-- Keeping each computation in its own lemma bounds the live kernel cache.
set_option maxHeartbeats 0 in
private theorem checked (i : Fin 120) :
    scores (bucket seeds[i.val]!) = expected[i.val]! := by
  -- The offset table is untrusted. Each bucket is computed here from
  -- the same seed and every gap-free word must match a decoded row.
  suffices h : (bucket seeds[i.val]!).length = expected[i.val]!.1 ∧
      ((bucket seeds[i.val]!).filter gapFree).length = expected[i.val]!.2.1 ∧
      Lanes.Nine.check ((bucket seeds[i.val]!).filter gapFree) Lanes.Nine.offsets[i.val]! =
        some expected[i.val]!.2.2 by
    have same : noExchange = Lanes.Orbit.passes := by
      funext p
      delta noExchange
      simp only [Lanes.Orbit.passes,Lanes.Orbit.everyCut,List.length_map]
    unfold scores
    rw [same]
    exact Prod.ext h.1 (Prod.ext h.2.1 (Lanes.Nine.count h.2.2))
  fin_cases i <;> (as_aux_lemma => decide +kernel)

theorem counts9 : tally 8=(40320,3106,2530) := combine checked

theorem counts7and9 : (tally 6).1=720 ∧ (tally 6).2.2=46 ∧ tally 8=(40320,3106,2530) := by
  rw [counts7,counts9]; exact ⟨rfl,rfl,rfl⟩

#print axioms counts5
#print axioms counts7
#print axioms counts9
#print axioms counts7and9
end PetalSmall
