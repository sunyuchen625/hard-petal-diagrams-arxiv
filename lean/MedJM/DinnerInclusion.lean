import DinnerMoment

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {k j : ℕ} {S T : Finset (H m)}

def fall (k j : ℕ) := (k.descFactorial j:ℝ)
def percent (m k j : ℕ) := fall k j / fall (n m) j
def includeAll (T S : Finset (H m)) := T ⊆ S

theorem arrays_pos (h : k≤n m) : (arrays m k).Nonempty := by
  rw [←card_pos,array_card]
  exact Nat.choose_pos h

theorem falling (T : Finset (H m)) (z : T.card≤k) :
    ((arrays m k).filter (includeAll T)).card=(n m-T.card).choose (k-T.card) := by
  have e : Tᶜ.card = n m-T.card := by rw [card_compl,Fintype.card_fin]
  rw [←e,←card_powersetCard]
  apply card_bij (fun S _ => S \ T)
  · intro S h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,
      by rw [card_sdiff_of_subset b,member.mp a]⟩
  · intro S a U b d
    exact (sdiff_union_of_subset (show T ⊆ S from (mem_filter.mp a).2)).symm.trans
      (by rw [d];exact sdiff_union_of_subset (mem_filter.mp b).2)
  intro S a
  obtain ⟨b,d⟩ := mem_powersetCard.mp a
  have t : Disjoint S T := disjoint_left.mpr fun _ w => mem_compl.mp (b w)
  refine ⟨S∪T,mem_filter.mpr ⟨member.mpr ?_,subset_union_right⟩,?_⟩
  · rw [card_union_of_disjoint t,d];omega
  ext i
  by_cases u : i∈S
  · simp [u,disjoint_left.mp t u]
  simp [u]

theorem include_prob (h : k≤n m) (T : Finset (H m)) :
    avg (arrays m k) (fun S => bit (includeAll T S))=percent m k T.card := by
  have v : T.card≤n m := by simpa [H,Height,n] using card_le_univ T
  rcases le_or_gt T.card k with a|a
  · have b : 0<((n m).choose k:ℝ) := by exact_mod_cast Nat.choose_pos h
    have c : 0<((n m).choose T.card:ℝ) := by exact_mod_cast Nat.choose_pos v
    have d : 0<(T.card.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [pr,falling T a,array_card,percent,fall,fall,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul,Nat.cast_mul]
    have e : ((n m).choose k:ℝ) * k.choose T.card =
        (n m).choose T.card * (((n m-T.card).choose (k-T.card)):ℝ) :=
      by exact_mod_cast Nat.choose_mul a
    field_simp
    linarith
  rw [percent,fall,Nat.descFactorial_eq_zero_iff_lt.mpr a,Nat.cast_zero,zero_div,
    ←const (arrays_pos h) 0]
  exact same (fun S u => no (fun t => a.not_ge ((member.mp u) ▸ card_le_card t)))

end
end PetalProbability.Dinner
