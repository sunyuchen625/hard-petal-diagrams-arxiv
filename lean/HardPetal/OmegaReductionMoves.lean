import HardPetal.GammaSuperRigid
import HardPetal.PathComposition

namespace HardPetal.Omega

/-- The high blocks are recorded with ten subtracted. The terminal 9 is separate. -/
def reductionWord (P Q R : Word) : Word :=
  [0] ++ P.map (·+10) ++ [1,7,4,6] ++ Q.map (·+10) ++ [2,5,3,8] ++ R.map (·+10) ++ [9]

theorem rebase_nonincreasing (a b : Word) : ReachableNonincreasing (a++b) (b++a) := by
  by_cases h : 0 < a.length ∨ 0 < b.length
  · exact .step (.cyclic ⟨a.length, rotPos_append_swap a b h⟩) (by simp; omega) (.refl _)
  · have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst a
    simp
    exact .refl _

theorem rebase {B : Nat} (a b : Word) (cap : (a++b).length ≤ B) :
    ReachableBounded B (a++b) (b++a) := (rebase_nonincreasing a b).bounded cap

/-- Delete an internal pair, then restore the original cyclic starting position. -/
theorem delete_pair_nonincreasing (a b : Word) (x y : Nat) (unit : x+1=y ∨ y+1=x) :
    ReachableNonincreasing (a++[x,y]++b) ((a++b).map (fun z => if z < min x y then z else z-2)) := by
  let f := fun z => if z < min x y then z else z-2
  have h := rebase_nonincreasing a ([x,y]++b)
  simp only [List.cons_append, List.nil_append] at h
  have hd : TMinusAtHead (x :: y :: (b++a)) ((b++a).map f) :=
    ⟨x,y,b++a,rfl,unit,rfl⟩
  have hc := rebase_nonincreasing (b.map f) (a.map f)
  simpa [List.append_assoc, f] using h.trans
    (.step (.tMinus hd) (by simp; omega) (by simpa using hc))

theorem delete_pair {B : Nat} (a b : Word) (x y : Nat)
    (unit : x+1=y ∨ y+1=x) (cap : (a++[x,y]++b).length ≤ B) :
    ReachableBounded B (a++[x,y]++b) ((a++b).map (fun z => if z < min x y then z else z-2)) :=
  (delete_pair_nonincreasing a b x y unit).bounded cap

/-- Rotate the top and bottom heights to 0 and 1 and delete the pair.
All other heights fall by one in the original indexing of the survivors. -/
theorem stripExtremes_nonincreasing (A C : Word) (a b : Nat)
    (hpair : (a=0 ∧ b=(A++C).length+1) ∨ (b=0 ∧ a=(A++C).length+1))
    (hrange : ∀ x ∈ A++C, 0 < x ∧ x ≤ (A++C).length) :
    ReachableNonincreasing (A++[a,b]++C) ((A++C).map (·-1)) := by
  let N := (A++C).length+2
  let f := fun x => (x+1)%N
  have hn : (A++[a,b]++C).length = N := by simp [N]; omega
  have hz : f 0 = 1 := Nat.mod_eq_of_lt (by dsimp [N]; omega)
  have ht : f ((A++C).length+1) = 0 := Nat.mod_self _
  have pair : (f a = 1 ∧ f b = 0) ∨ (f a = 0 ∧ f b = 1) := by
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hz,ht⟩
    · exact Or.inr ⟨ht,hz⟩
  have hmin : min (f a) (f b) = 0 := by rcases pair with h | h <;> simp [h.1, h.2]
  have hunit : f a+1=f b ∨ f b+1=f a := by rcases pair with h | h <;> omega
  have hd := delete_pair_nonincreasing (A.map f) (C.map f) (f a) (f b) hunit
  rw [hmin] at hd
  simp only [Nat.not_lt_zero, ↓reduceIte, ← List.map_append, List.map_map] at hd
  have cancel : (A++C).map ((fun z => z-2) ∘ f) = (A++C).map (·-1) := by
    apply List.map_congr_left
    intro x hx
    have h := hrange x hx
    dsimp [f, Function.comp_def]
    rw [Nat.mod_eq_of_lt (by dsimp [N]; omega)]
    omega
  rw [cancel] at hd
  refine .step .rot (by simp) ?_
  unfold rotHeight
  rw [hn]
  simpa only [List.map_append, List.map_cons, List.map_nil, f] using hd

theorem stripExtremes {B : Nat} (A C : Word) (a b : Nat)
    (hpair : (a=0 ∧ b=(A++C).length+1) ∨ (b=0 ∧ a=(A++C).length+1))
    (hbnd : (A++C).length+2 ≤ B)
    (hrange : ∀ x ∈ A++C, 0 < x ∧ x ≤ (A++C).length) :
    ReachableBounded B (A++[a,b]++C) ((A++C).map (·-1)) :=
  (stripExtremes_nonincreasing A C a b hpair hrange).bounded (by simp at hbnd ⊢; omega)

end HardPetal.Omega
