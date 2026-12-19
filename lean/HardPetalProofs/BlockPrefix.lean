import BlockInflate

/-! After the two exchanges and five low deletions, the high bands
carry the surviving block with its height offset decreased by ten. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

def once (q p : Word) := ReachableWithInsertions (q.length+2) 1 q p

theorem once.finish (a : once q u) (b : ReachableNonincreasing u v) : once q v :=
  ReachableWithInsertions.append_nonincreasing a b

theorem recuts (h : Recut p q) : ReachableNonincreasing p q := by
  induction h with
  | refl => exact .refl _
  | cut _ c ih =>
    exact ih.trans (.step (.cyclic c) (cyclicEq_length c).ge (.refl _))
  | turn _ ih => exact ih.trans (.step .rot (by simp) (.refl _))
  | flip _ ih => exact ih.trans (.step .sym (by simp) (.refl _))

theorem once.before (a : once u v) (h : Recut q u) : once q v := by
  unfold once at *
  rw [h.length] at a
  cases a with
  | insert _ s i t => exact .insert (by omega) ((recuts h).trans s) i t

theorem high_bands (h : 1≤p.length) (z : Nat) (P Q R : Word) :
    inflate (z+10) p (reductionWord P Q R) =
      reductionWord (inflate z p P) (inflate z p Q) (inflate z p R) := by
  have high (L : Word) : inflate (z+10) p (L.map (·+10)) = (inflate z p L).map (·+10) :=
    inflate_raised 10 z p L h
  unfold reductionWord
  simp only [cat,high]
  have a : ∀ x ∈ [0], x<z+10 := by simp
  have b : ∀ x ∈ [1,7,4,6], x<z+10 := by simp
  have c : ∀ x ∈ [2,5,3,8], x<z+10 := by simp
  have d : ∀ x ∈ [9], x<z+10 := by simp
  rw [low _ a,low _ b,low _ c,low _ d]

theorem carry (hp : IsPetalWord p) (hq : IsPetalWord q)
    {P Q R : Word} (src : q=reductionWord P Q R) (odd : Q.length%2=1)
    (tail : P++Q++R=u) (rest : ReachableNonincreasing (inflate z p u) p) :
    once (inflate (z+10) p q) p := by
  subst q u
  refine once.finish ?_ rest
  have parity' := parity hp.1 (z+10) (reductionWord P Q R)
  rw [high_bands hp.2.1] at parity' ⊢
  rw [cat,cat]
  exact reduction_prefix_one _ _ _ ((parity hp.1 z Q).trans odd) (parity'.trans hq.1)

theorem tail_valid (hq : IsPetalWord q)
    {P Q R : Word} (src : q=reductionWord P Q R) (odd : Q.length%2=1)
    (tail : P++Q++R=u) : IsPetalWord u ∧ u.length+10=q.length := by
  subst q u
  exact ⟨(reduction_prefix P Q R odd hq.1).preserves_isPetalWord hq,
    by simp [reductionWord]; omega⟩

end HardPetal.Block
