import LengthsTail

namespace PetalProbability.Lengths
open Finset Chance Local Marks Series
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def layerEvent (k : Marking m) (t : ℕ) (p : P m) :=
  readAt k.1 k.2.1 k.2.2 p.symm∈layer m t
theorem probability (k : Marking m) (t : ℕ) :
    Pr (layerEvent k t)=((layer m t).card:ℝ)/(2*m+5).factorial := by
  let e : P m ≃ Deal m := (Equiv.symmEquiv (H m) (H m)).trans <|
    Equiv.equivCongr (layout k.1 k.2.2).symm (Equiv.subRight k.2.1)
  have v (p : P m) : p∈univ.filter (layerEvent k t) ↔ e p∈layer m t := by
    rw [mem_filter,and_iff_right (mem_univ _)];rfl
  rw [Pr,mean,pr,card_equiv e v,card_univ]
  simp [P,Cycle,Height,Fintype.card_perm]

theorem at_layer (h : 20≤m) (a : 3≤t) (b : t≤m/2) :
    Pr (fun p : P m => ∃ r : Cut p, r.rows.card=t)≤4*f m t := by
  have d := union_bound (u:=univ) (A:=fun p : P m => ∃ r : Cut p, r.rows.card=t)
    (univ : Finset (Marking m)) (fun p k => layerEvent k t p)
    (fun _ _ ⟨r,l⟩ => ⟨(r.base,r.loc,r.slots),mem_univ _,l ▸ r.in_layer⟩)
    (fun k _ => (probability k t).le)
  rw [card_univ] at d
  have u := layer_card b
  rw [ite_eq_right (show t≠0 by omega)] at u
  have g : 0≤f m t := by unfold f;positivity
  have z := big (show 10≤m by omega)
  have w := Marks.positive h 2 (by norm_num)
  have y := Marks.positive h 4 (by norm_num)
  refine d.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right u
    (by positivity)) (by positivity)).trans ?_)
  have r : 2*(m:ℝ)+2=N m-3 := by unfold N;ring
  rw [r]
  calc
    _ = (Fintype.card (Marking m):ℝ)*(2*m).factorial/(2*m+5).factorial*(N m-3)*f m t := by ring
    _ ≤ _ := by
      rw [PetalProbability.Match.count_markings m (N:=N m) rfl]
      exact mul_le_mul_of_nonneg_right (by field_simp;nlinarith) g

theorem beyond (h : 20≤m) :
    Pr (m:=m) (fun p => ∃ r : Cut p, 3≤r.rows.card) ≤ 7200/(N m)^3 := by
  have b := sumPr (m:=m) (range (m/2-2)) (fun p j => ∃ r : Cut p, r.rows.card=j+3)
    (A:=fun p => ∃ r : Cut p, 3≤r.rows.card) (fun p ⟨r,g⟩ =>
      ⟨r.rows.card-3,mem_range.mpr (by have := r.parts.1;omega),r,by omega⟩)
  refine b.trans ?_
  have v := mul_le_mul_of_nonneg_left (tail_sum h) (by norm_num : (0:ℝ)≤4)
  rw [mul_sum] at v
  exact (sum_le_sum (fun i t => at_layer h (by omega : 3≤ i+3)
    (by have := mem_range.mp t;omega))).trans (v.trans_eq (by ring))

def upperLimit : ℝ := 81^4*256+7200
theorem large_cost (h : 20≤m) : Pr (m:=m) large ≤ upperLimit/(N m)^3 := by
  refine (Series.le ?_).trans ((orPr ..).trans ((add_le_add (medium h) (beyond h)).trans_eq ?_))
  · rintro p ⟨r,k⟩
    have := r.width_bounds
    rcases (show r.rows.card=2 ∨ 3≤r.rows.card by omega) with t|t
    · exact .inl ⟨_,r.middle t⟩
    exact .inr ⟨_,t⟩
  rw [upperLimit,add_div]

end
end PetalProbability.Lengths
