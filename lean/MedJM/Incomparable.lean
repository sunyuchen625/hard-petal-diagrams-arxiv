import SampleWord

namespace HardPetal.MedJM
open Chords Block Omega Shield
variable {p q : Word} {N : ℕ}

open PetalProbability.Events PetalProbability.Sample

theorem trefoil_test : 1 ∉ tests (linearWord 2) := by decide +kernel

theorem gamma_deletion :
    TMinusAtHead (rotPos 3 gamma11Word) (rotPos 3 gammaWord) ∧
    ReachableBounded 11 gamma11Word gammaWord := by
  have d : TMinusAtHead (rotPos 3 gamma11Word) (rotPos 3 gammaWord) :=
    ⟨6,7,[9,3,10,8,1,5,0,2,4],rfl,.inl rfl,rfl⟩
  refine ⟨d,.step _ _ _ le_rfl (.cyclic ⟨3,rfl⟩)
    (.step _ _ _ le_rfl (.tMinus d) (.step _ _ _ (by decide) (.cyclic ?_)
      (.refl _ (by decide))))⟩
  exact cyclicEq_symm ⟨3,rfl⟩

theorem gamma_hard : Hard gamma11Word :=
  ⟨1,2,⟨(isPetalWordB_true_iff _).mp (by decide),fun _ a _ => a.2.1,
    gamma_insertion_excess_chain.2.1⟩,by decide⟩

/-- Last paragraph of Section 5. Both witnesses live in the same
normalized sample spaces as the probabilities in the paper. -/
theorem incomparable :
    (∃ p : PetalProbability.Events.Sample 0, word p=linearWord 2 ∧ C p ∧ D p ∧ Minimum (word p) ∧ ¬Hard (word p)) ∧
    (∃ p : PetalProbability.Events.Sample 3, word p=gamma11Word ∧ Hard (word p) ∧ ¬D p) := by
  obtain ⟨x,g⟩ := of_word (m:=0) minimum_five.1 rfl rfl
  obtain ⟨y,f⟩ := of_word (m:=3) ((isPetalWordB_true_iff gamma11Word).mp (by decide)) rfl rfl
  have a : C x := by rw [C,g];exact trefoil_test
  have b : Minimum (word x) := by rw [g];exact minimum_five
  refine ⟨⟨x,g,a,r_d (c_r a),b,fun v =>
    (hard_criterion b.1).mp v ⟨_,b,.refl _ le_rfl⟩⟩,y,f,by rw [f];exact gamma_hard,?_⟩
  rw [D,f]
  exact fun t => (by decide : ¬gamma11Word.length≤gammaWord.length)
    (t gammaWord gamma_deletion.2)

end HardPetal.MedJM
