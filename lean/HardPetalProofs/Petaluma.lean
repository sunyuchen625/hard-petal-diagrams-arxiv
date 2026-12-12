import ExchangeCount
import Mathlib.Logic.Equiv.Fin.Basic

namespace PetalProbability
open Finset
open scoped Classical
noncomputable section

abbrev Cycle (m : ℕ) := Equiv.Perm (Height m)
abbrev Order (m : ℕ) := Fin (m+2) × Fin (m+1) × Bool × Bool
abbrev Marking (m : ℕ) := Height m × Height m × Order m
variable {m : ℕ}

/-- The base followed by the consecutive two-element slots of its matching. -/
def positions (b : Height m) : Option (Fin (m+2) × Bool) ≃ Height m :=
  let pairs := (Equiv.prodCongr (Equiv.refl (Fin (m+2))) finTwoEquiv.symm).trans finProdFinEquiv
  (Equiv.optionCongr pairs).trans <| (finSuccEquiv ((m+2)*2)).symm.trans <|
    (finCongr (show (m+2)*2+1 = 2*m+5 by omega)).trans (Equiv.addLeft b)

theorem positions_pair (b : Height m) (i : Fin (m+2)) (d : Bool) :
    positions b (some (i,d)) = b + (⟨d.toNat + 2*i.val + 1,by cases d <;> simp <;> omega⟩ : Height m) := by
  cases d <;> rfl

def pairOrder (o : Order m) : Option (Option (Fin m)) ≃ Fin (m+2) :=
  (Equiv.optionCongr (finSuccEquiv' o.2.1).symm).trans (finSuccEquiv' o.1).symm

def orient (o : Order m) (i : Option (Option (Fin m))) : Equiv.Perm Bool :=
  let d := match i with
    | none => o.2.2.1
    | some none => o.2.2.2
    | some (some _) => false
  ⟨(d ^^ ·),(d ^^ ·),by intro a; cases d <;> cases a <;> rfl,
    by intro a; cases d <;> cases a <;> rfl⟩

def layout (b : Height m) (o : Order m) : Slot m ≃ Height m :=
  (Equiv.optionCongr ((Equiv.prodCongrRight (orient o)).trans
    (Equiv.prodCongr (pairOrder o) (Equiv.refl Bool)))).trans (positions b)

def readAt (b x : Height m) (o : Order m) (p : Cycle m) : Deal m :=
  (layout b o).trans (p.trans (Equiv.subRight x))

def gapFree (p : Cycle m) : Prop :=
  ∀ i, p (i+1) ≠ p i + 1 ∧ p i ≠ p (i+1) + 1

private theorem succ_val {u v : Height m} (h : u.val+1=v.val) : u+1=v := by
  apply Fin.ext
  rw [Fin.val_add_one,ite_eq_right]
  · exact h
  · intro e; rw [e, Fin.val_last] at h; omega

theorem readAt_separated {p : Cycle m} (h : gapFree p) (b x : Height m) (o : Order m) :
    separated (readAt b x o p) := by
  intro i
  let j := pairOrder o i
  let u := positions b (some (j,false))
  let v := positions b (some (j,true))
  have eq : u+1=v := by
    dsimp only [u,v]
    rw [positions_pair, positions_pair, add_assoc]
    congr 1
    exact succ_val (by simp; omega)
  have H := h u
  rw [eq] at H
  have hn : (p u - x).val+1 ≠ (p v - x).val ∧ (p v - x).val+1 ≠ (p u - x).val := by
    constructor
    · intro he; apply H.1
      apply (Equiv.subRight x).injective
      simp only [Equiv.subRight_apply]
      rw [←succ_val he, add_sub_right_comm]
    · intro he; apply H.2
      apply (Equiv.subRight x).injective
      simp only [Equiv.subRight_apply]
      rw [←succ_val he, add_sub_right_comm]
  change (p (positions b (some (j,orient o i false))) - x).val+1 ≠
    (p (positions b (some (j,orient o i true))) - x).val ∧
    (p (positions b (some (j,orient o i true))) - x).val+1 ≠
    (p (positions b (some (j,orient o i false))) - x).val
  have ne := (orient o i).injective.ne (by decide : false ≠ true)
  cases h₀ : orient o i false <;> cases h₁ : orient o i true
  · exact (ne (h₀.trans h₁.symm)).elim
  · exact hn
  · exact hn.symm
  · exact (ne (h₀.trans h₁.symm)).elim

def entry (p : Cycle m) (b x : Height m) (i : Fin (m+2)) (d : Bool) : ℕ :=
  (p (positions b (some (i,d))) - x).val

def paired (p : Cycle m) (b x : Height m) (u v : ℕ) : Prop :=
  ∃ i d, entry p b x i d = u ∧ entry p b x i (!d) = v

theorem paired.symm {p : Cycle m} {b x : Height m} {u v : ℕ}
    (h : paired p b x u v) : paired p b x v u := by
  obtain ⟨i,d,h₁,h₂⟩ := h
  exact ⟨i,!d,h₂,by simpa using h₁⟩

/-- Ordinary exchanges with the two distinguished pairs in the matching at b. -/
structure ExchangeAt (p : Cycle m) (b x : Height m) (u w : ℕ) : Prop where
  gap : u+2 ≤ w
  top : w+1 < 2*m+5
  outer : paired p b x u (w+1)
  inner : paired p b x (u+1) w
  closed : ∀ i, entry p b x i false ∈ Ico (u+2) w ↔ entry p b x i true ∈ Ico (u+2) w

def hasExchange (p : Cycle m) : Prop :=
  ∃ b x : Height m, ∃ u w, ExchangeAt p b x u w

private theorem place {p : Cycle m} {b x : Height m} {u v s t : ℕ}
    (h₁ : paired p b x u v) (h₂ : paired p b x s t) (hs : u ≠ s) (ht : u ≠ t) :
    ∃ o : Order m,
      (readAt b x o p (some (none,false))).val = u ∧
      (readAt b x o p (some (none,true))).val = v ∧
      (readAt b x o p (some (some none,false))).val = s ∧
      (readAt b x o p (some (some none,true))).val = t := by
  obtain ⟨i,d,h₀,h₁⟩ := h₁
  obtain ⟨j,c,h₂,h₃⟩ := h₂
  have hne : j ≠ i := by
    rintro rfl
    cases c <;> cases d <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
  refine ⟨(i,k,d,c),?_,?_,?_,?_⟩
  · cases d <;> exact h₀
  · cases d <;> exact h₁
  · cases c <;> exact h₂
  · cases c <;> exact h₃

private theorem rotate_val (p : Cycle m) (b x : Height m) (o : Order m)
    (r : Height m) (z : Slot m) :
    (readAt b (x+r) o p z).val = if r.val ≤ (readAt b x o p z).val then
      (readAt b x o p z).val-r.val else 2*m+5+(readAt b x o p z).val-r.val := by
  change (p (layout b o z)-(x+r)).val = _
  rw [← sub_sub]
  change (readAt b x o p z-r).val = _
  rw [Fin.val_sub]
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega


private theorem offBlocks (q : Deal m) (z : Fin m × Bool) :
    (q (freeSlot m z)).val ≠ (q (some (none,false))).val ∧
    (q (freeSlot m z)).val ≠ (q (some (none,true))).val ∧
    (q (freeSlot m z)).val ≠ (q (some (some none,false))).val ∧
    (q (freeSlot m z)).val ≠ (q (some (some none,true))).val := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro he <;> have := q.injective (Fin.ext he) <;> cases this

private theorem residual {p : Cycle m} {b x : Height m} {u w : ℕ} (h : ExchangeAt p b x u w)
    (o : Order m) (i : Fin m) :
    (readAt b x o p (freeSlot m (i,false))).val ∈ Ico (u+2) w ↔
      (readAt b x o p (freeSlot m (i,true))).val ∈ Ico (u+2) w :=
  h.closed (pairOrder o (some (some i)))

/-- If just one further pair lies in the short interval, reuse it with the inner marked pair. -/
theorem eliminateOne {p : Cycle m} (hf : gapFree p) (b x : Height m) (o : Order m)
    (a : ℕ) (ha : a ≤ m) (h : Marked (readAt b x o p) a)
    (hw : whole (occupied (readAt b x o p) a)) :
    ∃ y : Height m, ∃ o' : Order m, admissible (readAt b y o' p) := by
  have hs := readAt_separated hf b x o
  by_cases hc : (occupied (readAt b x o p) a).card = 2
  · obtain ⟨rfl,hb,i,d,hi,hj⟩ := onePair ha h hs hw hc
    have outer : paired p b x 1 5 := by
      let v := orient o (some none)
      have e : (!v false) = v true := by
        have ne := v.injective.ne (by decide : false ≠ true)
        cases hl : v false <;> cases hr : v true <;> simp_all only [Bool.not_false,Bool.not_true]
      refine ⟨pairOrder o (some none),v false,h.innerLeft,?_⟩
      rw [e]
      exact h.innerRight
    have inner : paired p b x 2 4 :=
      ⟨pairOrder o (some (some i)),d,by cases d <;> exact hi,by cases d <;> exact hj⟩
    obtain ⟨o',h₀,h₁,h₂,h₃⟩ := place outer inner (by decide) (by decide)
    let r : Height m := ⟨1,by omega⟩
    have mark : Marked (readAt b (x+r) o' p) 1 := by
      constructor <;> rw [rotate_val] <;> simp [h₀,h₁,h₂,h₃,r]
    have base : (readAt b x o' p none).val = 3 := hb
    have empty : occupied (readAt b (x+r) o' p) 1 = ∅ := by
      rw [←card_eq_zero,occupied_card (by omega) mark,rotate_val,base]
      simp [r]
    refine ⟨x+r,o',readAt_separated hf _ _ _,1,by omega,mark,?_,?_⟩
    · simp [empty,whole]
    · simp [empty]
  · exact ⟨x,o,hs,a,ha,h,hw,hc⟩

theorem normalize {p : Cycle m} (hf : gapFree p) (he : hasExchange p) :
    ∃ b x : Height m, ∃ o : Order m, admissible (readAt b x o p) := by
  obtain ⟨b,x,u,w,h⟩ := he
  have gap := h.gap
  have top := h.top
  refine ⟨b,?_⟩
  by_cases short : w-u-2 ≤ m
  · obtain ⟨o,h₀,h₁,h₂,h₃⟩ := place h.outer h.inner (by omega) (by omega)
    let r : Height m := ⟨u,by omega⟩
    refine eliminateOne hf b (x+r) o (w-u-2) short ?_ ?_
    · constructor <;> rw [rotate_val] <;>
        simp only [h₀,h₁,h₂,h₃,r] <;> split <;> omega
    · intro i
      have hi := residual h o i
      simp only [occupied,mem_filter,mem_univ,true_and,rotate_val,mem_Ico,r] at hi ⊢
      split_ifs <;> omega
  · obtain ⟨o,h₀,h₁,h₂,h₃⟩ := place h.inner.symm h.outer.symm (by omega) (by omega)
    let r : Height m := ⟨w,by omega⟩
    refine eliminateOne hf b (x+r) o (2*m+5-w+u-2) (by omega) ?_ ?_
    · constructor <;> rw [rotate_val] <;>
        simp only [h₀,h₁,h₂,h₃,r] <;> split <;> omega
    · intro i
      have hi := residual h o i
      have hl := offBlocks (readAt b x o p) (i,false)
      have hr := offBlocks (readAt b x o p) (i,true)
      rw [h₀,h₁,h₂,h₃] at hl hr
      simp only [occupied,mem_filter,mem_univ,true_and,rotate_val,mem_Ico,r] at hi ⊢
      split_ifs <;> omega

def loss (m : ℕ) : Finset (Cycle m) :=
  univ.filter fun p => gapFree p ∧ hasExchange p

private def reading (k : Marking m) : Cycle m ≃ Deal m :=
  Equiv.equivCongr (layout k.1 k.2.2).symm (Equiv.subRight k.2.1)

theorem loss_card (m : ℕ) :
    (loss m).card ≤ Fintype.card (Marking m) *
      ((univ : Finset (Deal m)).filter admissible).card := by
  let F := (univ : Finset (Deal m)).filter admissible
  let witnesses (k : Marking m) := F.map (reading k).symm.toEmbedding
  have cover : loss m ⊆ univ.biUnion witnesses := by
    intro p hp
    obtain ⟨hf,he⟩ := (mem_filter.mp hp).2
    obtain ⟨b,x,o,h⟩ := normalize hf he
    let k : Marking m := (b,x,o)
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_map.mpr
      ⟨reading k p,mem_filter.mpr ⟨mem_univ _,h⟩,(reading k).symm_apply_apply p⟩⟩
  refine ((card_le_card cover).trans card_biUnion_le).trans_eq ?_
  simp [witnesses,F]

private theorem prefactor (m : ℕ) {N : ℝ} (h : N=2*(m:ℝ)+5) :
    (Fintype.card (Marking m) : ℝ) * (2*m).factorial / (2*m+5).factorial =
      N/((N-2)*(N-4)) := by
  have hp : (0:ℝ) < (2*m).factorial := by exact_mod_cast Nat.factorial_pos _
  subst N
  simp only [Marking, Height, Order, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Nat.factorial_succ]
  push_cast
  rw [show 2*(m:ℝ)+5-2=2*m+3 by ring, show 2*(m:ℝ)+5-4=2*m+1 by ring]
  field_simp
  ring

/-- The explicit upper bound of Theorem 5.1 for uniform linear representatives. -/
theorem exchangeLoss {m : ℕ} (hm : 2 ≤ m) :
    let N : ℝ := 2*m+5
    ((loss m).card : ℝ) / Fintype.card (Cycle m) ≤ N*(N+2)/((N-2)*(N-4)*(N-6)) := by
  intro N
  have hF : Fintype.card (Cycle m) = (2*m+5).factorial := by
    simp [Cycle, Height, Fintype.card_perm]
  rw [hF]
  have bound := admissible_card hm
  have card := (Nat.cast_le (α:=ℝ)).mpr (loss_card m)
  rw [Nat.cast_mul] at card
  refine (div_le_div_of_nonneg_right
    (card.trans (mul_le_mul_of_nonneg_left bound (by positivity))) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (sharpFactor hm (N:=N) rfl)
  rw [← prefactor m (N:=N) rfl, show N-3=2*(m:ℝ)+2 by dsimp [N]; ring]
  ring

end
end PetalProbability

#print axioms PetalProbability.positions_pair
#print axioms PetalProbability.succ_val
#print axioms PetalProbability.readAt_separated
#print axioms PetalProbability.paired.symm
#print axioms PetalProbability.place
#print axioms PetalProbability.rotate_val
#print axioms PetalProbability.offBlocks
#print axioms PetalProbability.residual
#print axioms PetalProbability.eliminateOne
#print axioms PetalProbability.normalize
#print axioms PetalProbability.loss_card
#print axioms PetalProbability.prefactor
#print axioms PetalProbability.exchangeLoss
