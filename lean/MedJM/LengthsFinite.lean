import LengthsMiddle

namespace PetalProbability.Lengths
open Finset Chance Local Marks Series
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem family (h : 20≤m) (B : Finset (H m)) (k : B.card≤9) :
    Pr (fun p => ∃ G : Dinner.Graph m, G⊆B ×ˢ B ∧ Dinner.simple G ∧ G.card=4 ∧
      Dinner.contains G p) ≤ 81^4*scale m 4 := by
  let W := ((B ×ˢ B).powersetCard 4).filter Dinner.simple
  have b : (W.card:ℝ)≤81^4 := by
    have u : W.card ≤ 81^4 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powersetCard,card_product]
      exact (Nat.choose_le_pow ..).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul k k) _)
    exact_mod_cast u
  refine (union_bound W (fun p G => Dinner.contains G p) ?_ ?_).trans
    (mul_le_mul_of_nonneg_right b (scale_pos ..).le)
  · exact fun _ _ ⟨G,i,j,v,l⟩ => ⟨G,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨i,v⟩,j⟩,l⟩
  intro G a
  obtain ⟨t,g⟩ := mem_filter.mp a
  have e := (mem_powersetCard.mp t).2
  rw [←e]
  exact Marks.cost h g (by omega)

theorem medium (h : 20≤m) :
    Pr (m:=m) (fun p => ∃ x, abundant x p) ≤ (81:ℝ)^4*256/(N m)^3 := by
  have y (x : H m) : (box x).card≤9 := card_image_le.trans_eq (card_range _)
  refine (union_bound (univ : Finset (H m)) (fun p x => abundant x p)
    (fun _ _ ⟨x,t⟩ => ⟨x,mem_univ _,t⟩) (fun x _ => family h (box x) (y x))).trans_eq ?_
  have := pos m
  rw [card_univ,size,scale];field_simp;ring

end
end PetalProbability.Lengths
