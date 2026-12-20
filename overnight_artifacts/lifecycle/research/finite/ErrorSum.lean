import ChangedPairs

/-! The loss and gain bounds are one-sided. Do not add their absolute
values. The two exceptional sectors contribute with the same sign. -/
namespace PetalProbability.Switch
open Finset Stein
noncomputable section
variable {m : ℕ} {d : Height m}

theorem error_edge (h : d=1 ∨ d=last m) :
    subtotal d = -(∑ p ∈ sector (1:Height m), grad (rate m) (count p)) := by
  have e : subtotal d=-(∑ p ∈ sector d, grad (rate m) (count p)) := by
    rw [subtotal,← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro p hp
    rw [error,after,(mem_filter.mp hp).2,endpoint p h,grad]
    ring
  rw [e]
  rcases h with rfl|rfl
  · rfl
  · rw [endpoints_sum]

theorem ends (hm : 2≤m) :
    -(ceiling*(Fintype.card (Cycle m):ℝ)/(2*m+5)) ≤ subtotal (1:Height m)+subtotal (last m) ∧
    subtotal (1:Height m)+subtotal (last m) ≤ 0 := by
  obtain ⟨lo,hi⟩:=rate_bounds _ hm
  have a : (∑ p ∈ sector (1:Height m), grad (rate m) (count p)) ≥ 0 :=
    sum_nonneg fun p _ => (bounds lo hi (count p)).1
  have b : (∑ p : Cycle m, (count p:ℝ)*grad (rate m) (count p)) ≤
      ∑ _ : Cycle m, ceiling := sum_le_sum fun p _ => (bounds lo hi (count p)).2.2
  rw [count_sum,sum_const,nsmul_eq_mul,card_univ] at b
  rw [error_edge (.inl rfl),error_edge (.inr rfl)]
  refine ⟨?_,by linarith⟩
  rw [neg_le,le_div_iff₀ (by positivity)]
  linarith

theorem middle (hm : 2≤m) :
    -(2*ceiling*(Fintype.card (Cycle m):ℝ)/(2*m+5)) ≤ (∑ d ∈ active m, subtotal d) ∧
    (∑ d ∈ active m, subtotal d) ≤ 3*ceiling*(Fintype.card (Cycle m):ℝ)/(2*m+5) := by
  have L:=sum_le_sum (s:=active m) fun d hd => (active_subtotal hm hd).1
  have U:=sum_le_sum (s:=active m) fun d hd => (active_subtotal hm hd).2
  rw [sum_const,nsmul_eq_mul,active_card] at L U
  push_cast at L U
  rw [mass m]
  let c:=(sector (1:Height m)).card
  have x : 0≤(m:ℝ)*(c:ℝ) := by positivity
  have y : 0≤(c:ℝ) := by positivity
  have z : 0≤(m:ℝ)^2*(c:ℝ) := by positivity
  unfold c at x y z
  refine ⟨le_trans ?_ L, le_trans U ?_⟩
  · unfold ceiling
    field_simp
    nlinarith
  · unfold ceiling
    field_simp
    nlinarith

theorem total (hm : 2≤m) :
    |∑ p : Cycle m, error p| ≤ 3*ceiling*(Fintype.card (Cycle m):ℝ)/(2*m+5) := by
  have h : (∑ p : Cycle m, error p) = ∑ d ∈ indices m, subtotal d := (partition error).symm
  obtain ⟨a,b⟩:=ends hm
  obtain ⟨c,d⟩:=middle hm
  rw [h,split_slots,abs_le]
  constructor
  · have j : 3*ceiling*(Fintype.card (Cycle m):ℝ)/(2*m+5) =
        ceiling*(Fintype.card (Cycle m):ℝ)/(2*m+5) +
        2*ceiling*(Fintype.card (Cycle m):ℝ)/(2*m+5) := by ring
    linarith
  · linarith

end
end PetalProbability.Switch
#print axioms PetalProbability.Switch.total
