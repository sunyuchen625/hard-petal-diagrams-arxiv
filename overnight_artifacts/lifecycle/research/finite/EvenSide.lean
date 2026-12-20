import FreeLabels

/-! Pick the full interval that omits the basepoint. The larger
counting set may include a=m+1, so we do not assume a≤m. -/
namespace PetalProbability.Match
open Finset
open scoped Classical
variable {m t y : ℕ} {s : Finset (Fin m × Bool)}

theorem region_exists (hm : 2≤m) (ht : t≤m/2) (nt : t≠1) (hy : y ∈ baseChoices m t) :
    ∃ l R, Region m (intervalSize t y) y R ∧ (∀ i<R.card, l+i ∈ R) ∧
      4≤R.card ∧ R.card%2=0 := by
  have lower : y≤2*t+2 ∨ (2≤t ∧ y≥2*t+4) := by
    unfold baseChoices at hy
    split at hy
    · simp only [mem_singleton] at hy
      omega
    · simp only [mem_union,mem_Ico] at hy
      omega
  rcases lower with k|⟨k,h⟩
  · rw [intervalSize,ite_eq_left k]
    refine ⟨2*t+5,Ico (2*t+5) (2*m+5),⟨?_,?_⟩,?_,?_,?_⟩
    · simp only [mem_Ico,free]; intros; omega
    · simp only [mem_Ico,free]; intros; omega
    · simp only [Nat.card_Ico,mem_Ico]; intros; omega
    · rw [Nat.card_Ico]; omega
    · rw [Nat.card_Ico]; omega
  · rw [intervalSize,ite_eq_right (by omega)]
    refine ⟨2,Ico 2 (2*t+2),⟨?_,?_⟩,?_,?_,?_⟩
    · simp only [mem_Ico,free]; intros; omega
    · simp only [mem_Ico,free]; intros; omega
    · simp only [Nat.card_Ico,mem_Ico]; intros; omega
    · rw [Nat.card_Ico]; omega
    · rw [Nat.card_Ico]; omega

private theorem union_fraction {α β : Type} [DecidableEq β] (S : Finset α)
    (T : α → Finset β) (good : β → Prop) [DecidablePred good]
    (unique : ∀ i j p, p ∈ T i → p ∈ T j → i=j)
    (bound : ∀ i ∈ S, (((T i).filter good).card:ℝ) ≤ 3/8*(T i).card) :
    (((S.biUnion T).filter good).card:ℝ) ≤ 3/8*(S.biUnion T).card := by
  have disj : (S : Set α).PairwiseDisjoint T := by
    intro i _ j _ d
    exact disjoint_left.mpr fun p h k => d (unique i j p h k)
  rw [filter_biUnion,card_biUnion disj,Nat.cast_sum,mul_sum]
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  exact sum_le_sum bound

theorem layer_fraction (hm : 2≤m) (ht : t≤m/2) (nt : t≠1) :
    (((layer m t).filter separated).card:ℝ) ≤ 3/8*(layer m t).card := by
  unfold layer
  refine union_fraction _ _ _ ?_ ?_
  · intro i j p h k
    obtain ⟨_,_,a⟩:=mem_biUnion.mp h
    obtain ⟨_,_,b⟩:=mem_biUnion.mp k
    exact ((mem_filter.mp a).2.2.1).symm.trans (mem_filter.mp b).2.2.1
  intro y hy
  obtain ⟨l,R,reg,inc,hr,even⟩:=region_exists hm ht nt hy
  refine union_fraction _ _ _ ?_ ?_
  · intro i j p a b
    exact ((mem_filter.mp a).2.2.2).symm.trans (mem_filter.mp b).2.2.2
  intro s hs
  exact fibre reg (of_decide_eq_true (mem_filter.mp hs).2) inc hr even

theorem admissible_fraction (hm : 2≤m) :
    (((univ : Finset (Deal m)).filter admissible).card : ℝ) ≤
      3/8*((1+(2*(m:ℝ)+2)*(∑ j ∈ range (m/2-1), f m (j+2))) * (2*m).factorial) := by
  let L (t : ℕ) := (layer m t).filter separated
  have sub : (univ : Finset (Deal m)).filter admissible ⊆
      L 0 ∪ (range (m/2-1)).biUnion (fun j => L (j+2)) := by
    intro p hp
    have h:=(mem_filter.mp hp).2
    rcases mem_union.mp (admissible_mem h) with a|b
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨a,h.1⟩))
    obtain ⟨j,hj,b⟩:=mem_biUnion.mp b
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨b,h.1⟩⟩))
  calc
    _ ≤ (((L 0).card + ∑ j ∈ range (m/2-1), (L (j+2)).card : ℕ):ℝ) :=
      Nat.cast_le.mpr ((card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _)))
    _ ≤ 3/8 * ((2*m).factorial:ℝ) + ∑ j ∈ range (m/2-1),
        3/8*((2*(m:ℝ)+2)*f m (j+2)*(2*m).factorial) := by
      rw [Nat.cast_add,Nat.cast_sum]
      apply add_le_add
      · refine (layer_fraction hm (by omega : 0≤m/2) (by decide)).trans ?_
        exact mul_le_mul_of_nonneg_left (by simpa [f] using layer_card (m:=m) (t:=0) (by omega))
          (by norm_num)
      · refine sum_le_sum fun j hj => ?_
        have := mem_range.mp hj
        refine (layer_fraction hm (by omega : j+2≤m/2) (by omega)).trans ?_
        exact mul_le_mul_of_nonneg_left (by simpa using layer_card (m:=m) (t:=j+2) (by omega))
          (by norm_num)
    _ = _ := by rw [← mul_sum,← sum_mul,← mul_sum]; ring

end PetalProbability.Match
#print axioms PetalProbability.Match.region_exists
#print axioms PetalProbability.Match.layer_fraction
#print axioms PetalProbability.Match.admissible_fraction
