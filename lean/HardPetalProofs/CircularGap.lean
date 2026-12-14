import Petaluma
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Log

namespace CircularGap
open Finset
open scoped Classical
noncomputable section

/-! ### 1. General Bonferroni inequalities on finite sets -/

def bonfSum {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (F : ι → Finset α) (k : ℕ) : ℕ :=
  ∑ T ∈ powersetCard k (univ : Finset ι),
    (univ.filter fun u : α => ∀ e ∈ T, u ∈ F e).card

theorem bonfSum_eq {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (F : ι → Finset α) (k : ℕ) :
    bonfSum F k = ∑ u : α, ((univ.filter fun e : ι => u ∈ F e).card).choose k := by
  unfold bonfSum
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let A := univ.filter fun e : ι => u ∈ F e
  have hsub : ∀ T ∈ powersetCard k (univ : Finset ι),
      (∀ e ∈ T, u ∈ F e) ↔ T ∈ powersetCard k A := by
    intro T hT
    rw [mem_powersetCard] at hT ⊢
    constructor
    · intro h
      refine ⟨fun e he => mem_filter.mpr ⟨mem_univ _, h e he⟩, hT.2⟩
    · intro h e he
      exact (mem_filter.mp (h.1 he)).2
  trans ∑ T ∈ powersetCard k (univ : Finset ι), if T ∈ powersetCard k A then 1 else 0
  · refine sum_congr rfl fun T hT => by simp [hsub T hT]
  · rw [← card_filter]
    have hfilt : (powersetCard k (univ : Finset ι)).filter (· ∈ powersetCard k A) =
        powersetCard k A := by
      ext T
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_iff_right_iff_imp]
      exact fun h => h.2
    rw [hfilt, card_powersetCard, card_filter]

theorem bonfSum_zero {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (F : ι → Finset α) : bonfSum F 0 = Fintype.card α := by
  rw [bonfSum_eq]; simp

theorem alt_choose_sum (d K : ℕ) :
    ∑ k ∈ range (K + 1), (-1 : ℤ) ^ k * (d.choose k : ℤ) =
      if d = 0 then 1 else (-1 : ℤ) ^ K * ((d - 1).choose K : ℤ) := by
  induction K with
  | zero =>
    cases d <;> simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    cases d with
    | zero => simp
    | succ d' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ d' K]
      push_cast
      ring

theorem bonf_upper {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (F : ι → Finset α) {K : ℕ} (hK : Even K) :
    ((univ.filter fun u : α => ∀ e : ι, u ∉ F e).card : ℝ) ≤
      ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (bonfSum F k : ℝ) := by
  have hInt : ((univ.filter fun u : α => ∀ e : ι, u ∉ F e).card : ℤ) ≤
      ∑ k ∈ range (K + 1), (-1 : ℤ) ^ k * (bonfSum F k : ℤ) := by
    simp_rw [bonfSum_eq, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    simp_rw [alt_choose_sum]
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases h0 : (univ.filter fun e : ι => u ∈ F e).card = 0
    · have hall : ∀ e : ι, u ∉ F e := by
        intro e he
        have : e ∈ univ.filter fun e : ι => u ∈ F e := mem_filter.mpr ⟨mem_univ _, he⟩
        rw [card_eq_zero] at h0
        exact notMem_empty e (h0 ▸ this)
      simp [hall]
    · have hnot : ¬ ∀ e : ι, u ∉ F e := by
        intro hall
        apply h0
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun e _ => hall e
      simp only [h0, hnot, ↓reduceIte, Nat.cast_zero]
      rcases hK with ⟨r, rfl⟩
      have hev : (-1 : ℤ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hev, one_mul]
      exact Nat.cast_nonneg _
  exact_mod_cast hInt

theorem bonf_lower {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (F : ι → Finset α) {K : ℕ} (hK : Odd K) :
    ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (bonfSum F k : ℝ) ≤
      ((univ.filter fun u : α => ∀ e : ι, u ∉ F e).card : ℝ) := by
  have hInt : ∑ k ∈ range (K + 1), (-1 : ℤ) ^ k * (bonfSum F k : ℤ) ≤
      ((univ.filter fun u : α => ∀ e : ι, u ∉ F e).card : ℤ) := by
    simp_rw [bonfSum_eq, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    simp_rw [alt_choose_sum]
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases h0 : (univ.filter fun e : ι => u ∈ F e).card = 0
    · have hall : ∀ e : ι, u ∉ F e := by
        intro e he
        have : e ∈ univ.filter fun e : ι => u ∈ F e := mem_filter.mpr ⟨mem_univ _, he⟩
        rw [card_eq_zero] at h0
        exact notMem_empty e (h0 ▸ this)
      simp [hall]
    · have hnot : ¬ ∀ e : ι, u ∉ F e := by
        intro hall
        apply h0
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun e _ => hall e
      simp only [h0, hnot, ↓reduceIte, Nat.cast_zero]
      rcases hK with ⟨r, rfl⟩
      have hodd : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hodd]
      linarith [Nat.cast_nonneg (α := ℤ)
        (((univ.filter fun e : ι => u ∈ F e).card - 1).choose (2 * r + 1))]
  exact_mod_cast hInt

/-! ### 2. Directed cyclic adjacencies and circle contraction -/

def dirAdj (N : ℕ) [NeZero N] (b : Bool) (u v : Fin N) : Prop :=
  if b then v = u - 1 else v = u + 1

def edgeEvent (N : ℕ) [NeZero N] (e : Fin N × Bool) : Finset (Equiv.Perm (Fin N)) :=
  univ.filter fun σ => dirAdj N e.2 (σ e.1) (σ (e.1 + 1))

def isGapFree {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i : Fin N, σ (i + 1) ≠ σ i + 1 ∧ σ i ≠ σ (i + 1) + 1

def gapFreeSet (N : ℕ) [NeZero N] : Finset (Equiv.Perm (Fin N)) :=
  univ.filter isGapFree

theorem isGapFree_iff {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) :
    isGapFree σ ↔ ∀ e : Fin N × Bool, σ ∉ edgeEvent N e := by
  constructor
  · rintro h ⟨i, b⟩ he
    rw [edgeEvent, mem_filter] at he
    cases b
    · exact (h i).1 he.2
    · exact (h i).2 (eq_add_of_sub_eq he.2.symm)
  · intro h i
    constructor
    · intro h1
      exact h (i, false) (mem_filter.mpr ⟨mem_univ _, h1⟩)
    · intro h2
      exact h (i, true) (mem_filter.mpr ⟨mem_univ _, eq_sub_of_add_eq h2.symm⟩)

private theorem fin_add_one_val {n : ℕ} (a : Fin (n + 1)) :
    (a + 1).val = if a.val + 1 < n + 1 then a.val + 1 else 0 := by
  rw [Fin.val_add_one]
  by_cases h : a = Fin.last n
  · subst h; simp
  · have hlt : a.val < n := Fin.val_lt_last h
    simp [h, show a.val + 1 < n + 1 by omega]

private theorem add_one_ne_sub_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (u : Fin N) :
    u + 1 ≠ u - 1 := by
  intro h
  have h1 : (1 : Fin N) = -1 := by
    have := congrArg (· - u) h
    simpa [add_sub_cancel_left, sub_sub_cancel_left] using this
  have h2 : (1 : Fin N) + 1 = 0 := by
    have := congrArg (· + 1) h1
    simpa [neg_add_cancel] using this
  have hv : ((1 : Fin N) + 1).val = 0 := congrArg Fin.val h2
  have hv1 : (1 : Fin N).val = 1 := by
    change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega : 1 + 1 < N)] at hv
  omega

private def delFin {n : ℕ} (h x : Fin (n + 2)) (hx : x ≠ h) : Fin (n + 1) :=
  if hlt : x.val < h.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by
    have : x.val ≠ h.val := fun e => hx (Fin.ext e)
    omega⟩

private theorem delFin_val {n : ℕ} (h x : Fin (n + 2)) (hx : x ≠ h) :
    (delFin h x hx).val = if x.val < h.val then x.val else x.val - 1 := by
  unfold delFin; split_ifs <;> rfl

private theorem succAbove_val {n : ℕ} (h : Fin (n + 2)) (y : Fin (n + 1)) :
    (h.succAbove y).val = if y.val < h.val then y.val else y.val + 1 := by
  by_cases hlt : y.val < h.val
  · have : y.castSucc < h := Fin.lt_def.mpr hlt
    simp [Fin.succAbove_of_castSucc_lt, this, hlt]
  · have : h ≤ y.castSucc := Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega)
    simp [Fin.succAbove_of_le_castSucc, this, hlt]

private theorem delFin_succAbove {n : ℕ} (h : Fin (n + 2)) (y : Fin (n + 1)) :
    delFin h (h.succAbove y) (Fin.succAbove_ne h y) = y := by
  apply Fin.ext
  rw [delFin_val, succAbove_val]
  split_ifs <;> omega

private theorem succAbove_delFin {n : ℕ} (h x : Fin (n + 2)) (hx : x ≠ h) :
    h.succAbove (delFin h x hx) = x := by
  apply Fin.ext
  rw [succAbove_val, delFin_val]
  have hne : x.val ≠ h.val := fun e => hx (Fin.ext e)
  split_ifs <;> omega

private theorem delFin_zero {n : ℕ} {h : Fin (n + 2)} (hh : h ≠ 0) :
    delFin h 0 hh.symm = 0 := by
  apply Fin.ext
  rw [delFin_val]
  have : 0 < h.val := Nat.pos_of_ne_zero (fun e => hh (Fin.ext e))
  simp [this]

private theorem succAbove_zero {n : ℕ} {h : Fin (n + 2)} (hh : h ≠ 0) :
    h.succAbove 0 = 0 := by
  apply Fin.ext
  rw [succAbove_val]
  have : 0 < h.val := Nat.pos_of_ne_zero (fun e => hh (Fin.ext e))
  simp [this]

private theorem delFin_add_one {n : ℕ} (h a b : Fin (n + 2))
    (ha : a ≠ h) (hb : b ≠ h) (hab : b = a + 1) :
    delFin h b hb = delFin h a ha + 1 := by
  apply Fin.ext
  have hbv : b.val = if a.val + 1 < n + 2 then a.val + 1 else 0 := by
    rw [hab, fin_add_one_val]
  have hneA : a.val ≠ h.val := fun e => ha (Fin.ext e)
  have hneB : b.val ≠ h.val := fun e => hb (Fin.ext e)
  rw [delFin_val, fin_add_one_val, delFin_val]
  split_ifs at hbv ⊢ <;> omega

private theorem delFin_dirAdj {n : ℕ} (h a b : Fin (n + 2)) (d : Bool)
    (ha : a ≠ h) (hb : b ≠ h) (hab : dirAdj (n + 2) d a b) :
    dirAdj (n + 1) d (delFin h a ha) (delFin h b hb) := by
  cases d
  · exact delFin_add_one h a b ha hb hab
  · exact eq_sub_of_add_eq (delFin_add_one h b a hb ha (eq_add_of_sub_eq hab.symm)).symm

private theorem succAbove_add_one {n : ℕ} (y a b : Fin (n + 1)) (hh : Fin (n + 2))
    (hh0 : hh ≠ 0)
    (hadj : hh.val = y.val + 1 ∨ (y.val = 0 ∧ hh.val = n + 1) ∨ (y.val ≠ 0 ∧ hh.val = y.val))
    (hya : y ≠ a) (hyb : y ≠ b) (hab : b = a + 1) :
    hh.succAbove b = hh.succAbove a + 1 := by
  apply Fin.ext
  have hbv : b.val = if a.val + 1 < n + 1 then a.val + 1 else 0 := by
    rw [hab, fin_add_one_val]
  have hneA : y.val ≠ a.val := fun e => hya (Fin.ext e)
  have hneB : y.val ≠ b.val := fun e => hyb (Fin.ext e)
  have hhpos : 0 < hh.val := Nat.pos_of_ne_zero (fun e => hh0 (Fin.ext e))
  rw [succAbove_val, fin_add_one_val, succAbove_val]
  rcases hadj with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩ <;> split_ifs at hbv ⊢ <;> omega

private theorem succAbove_dirAdj {n : ℕ} (y a b : Fin (n + 1)) (hh : Fin (n + 2)) (d : Bool)
    (hh0 : hh ≠ 0)
    (hadj : hh.val = y.val + 1 ∨ (y.val = 0 ∧ hh.val = n + 1) ∨ (y.val ≠ 0 ∧ hh.val = y.val))
    (hya : y ≠ a) (hyb : y ≠ b) (hab : dirAdj (n + 1) d a b) :
    dirAdj (n + 2) d (hh.succAbove a) (hh.succAbove b) := by
  cases d
  · exact succAbove_add_one y a b hh hh0 hadj hya hyb hab
  · exact eq_sub_of_add_eq (succAbove_add_one y b a hh hh0 hadj hyb hya (eq_add_of_sub_eq hab.symm)).symm

private def contractPerm {n : ℕ} (i₀ : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm (Fin (n + 1)) where
  toFun x := delFin (σ i₀) (σ (i₀.succAbove x))
    (fun e => Fin.succAbove_ne i₀ x (σ.injective e))
  invFun y := delFin i₀ (σ.symm ((σ i₀).succAbove y))
    (fun e => Fin.succAbove_ne (σ i₀) y (by
      have := congrArg σ e
      simp at this))
  left_inv x := by
    simp only [succAbove_delFin, Equiv.symm_apply_apply, delFin_succAbove]
  right_inv y := by
    simp only [succAbove_delFin, Equiv.apply_symm_apply, delFin_succAbove]

private def expandPerm {n : ℕ} (i₀ h : Fin (n + 2)) (σ' : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) where
  toFun x := if hx : x = i₀ then h else h.succAbove (σ' (delFin i₀ x hx))
  invFun y := if hy : y = h then i₀ else i₀.succAbove (σ'.symm (delFin h y hy))
  left_inv x := by
    by_cases hx : x = i₀
    · simp [hx]
    · simp only [hx, ↓reduceDIte, Fin.succAbove_ne, delFin_succAbove, Equiv.symm_apply_apply,
        succAbove_delFin]
  right_inv y := by
    by_cases hy : y = h
    · simp [hy]
    · simp only [hy, ↓reduceDIte, Fin.succAbove_ne, delFin_succAbove, Equiv.apply_symm_apply,
        succAbove_delFin]

private theorem contract_expand {n : ℕ} (i₀ h : Fin (n + 2)) (σ' : Equiv.Perm (Fin (n + 1))) :
    contractPerm i₀ (expandPerm i₀ h σ') = σ' := by
  ext x
  simp only [contractPerm, expandPerm, Equiv.coe_fn_mk, ↓reduceDIte, Fin.succAbove_ne,
    delFin_succAbove]

private theorem expand_contract {n : ℕ} (i₀ : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 2))) :
    expandPerm i₀ (σ i₀) (contractPerm i₀ σ) = σ := by
  ext x
  by_cases hx : x = i₀
  · simp [expandPerm, hx]
  · simp only [expandPerm, contractPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte,
      succAbove_delFin]

/-- Choice of inserted height `h ≠ 0` adjacent to `y` on `Fin (n+1)` so that `dirAdj d h (h.succAbove y)`. -/
private def targetHeight {n : ℕ} (d : Bool) (y : Fin (n + 1)) : Fin (n + 2) :=
  if d then ⟨y.val + 1, by omega⟩
  else if y.val = 0 then Fin.last (n + 1) else ⟨y.val, by omega⟩

private theorem targetHeight_ne_zero {n : ℕ} (d : Bool) (y : Fin (n + 1)) :
    targetHeight d y ≠ 0 := by
  unfold targetHeight
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · split_ifs with hy
    · intro e; have := congrArg Fin.val e; simp at this
    · intro e; have := congrArg Fin.val e; exact hy (by simpa using this)
  · intro e; have := congrArg Fin.val e; simp at this

private theorem targetHeight_adj_spec {n : ℕ} (d : Bool) (y : Fin (n + 1)) :
    (targetHeight d y).val = y.val + 1 ∨
      (y.val = 0 ∧ (targetHeight d y).val = n + 1) ∨
      (y.val ≠ 0 ∧ (targetHeight d y).val = y.val) := by
  unfold targetHeight
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hy
    · exact Or.inr (Or.inl ⟨hy, rfl⟩)
    · exact Or.inr (Or.inr ⟨hy, rfl⟩)
  · simp only [↓reduceIte]
    exact Or.inl trivial

private theorem targetHeight_dirAdj {n : ℕ} (d : Bool) (y : Fin (n + 1)) :
    dirAdj (n + 2) d (targetHeight d y) ((targetHeight d y).succAbove y) := by
  unfold targetHeight dirAdj
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · split_ifs with hy
    · apply Fin.ext
      rw [succAbove_val, fin_add_one_val]
      simp [hy]
    · apply Fin.ext
      rw [succAbove_val, fin_add_one_val]
      simp only [lt_self_iff_false, ↓reduceIte]
      split_ifs <;> omega
  · apply eq_sub_of_add_eq
    apply Fin.ext
    rw [fin_add_one_val, succAbove_val]
    have hlt : y.val < (⟨y.val + 1, by omega⟩ : Fin (n + 2)).val := by dsimp; omega
    simp only [hlt, ↓reduceIte]
    have hlt2 : y.val + 1 < n + 2 := by omega
    simp only [hlt2, ↓reduceIte]

private theorem targetHeight_unique {n : ℕ} (d : Bool) {h u : Fin (n + 2)}
    (hh0 : h ≠ 0) (hu : u ≠ h) (hadj : dirAdj (n + 2) d h u) :
    h = targetHeight d (delFin h u hu) := by
  apply Fin.ext
  unfold targetHeight
  have huv : u.val = if d then (if h.val = 0 then n + 1 else h.val - 1)
                     else (if h.val + 1 < n + 2 then h.val + 1 else 0) := by
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show u = h + 1 from hadj, fin_add_one_val]
    · simp only [↓reduceIte]
      have h1 : h = u + 1 := eq_add_of_sub_eq hadj.symm
      have hv := congrArg Fin.val h1
      rw [fin_add_one_val] at hv
      have hpos : 0 < h.val := Nat.pos_of_ne_zero (fun e => hh0 (Fin.ext e))
      split_ifs at hv ⊢ <;> omega
  have hpos : 0 < h.val := Nat.pos_of_ne_zero (fun e => hh0 (Fin.ext e))
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at huv ⊢
  · split_ifs with hy
    · rw [delFin_val] at hy
      simp only [Fin.val_last]
      split_ifs at huv hy <;> omega
    · rw [delFin_val] at hy ⊢
      split_ifs at huv hy ⊢ <;> omega
  · rw [delFin_val]
    split_ifs at huv ⊢ <;> omega

/-! ### 3. Anchored permutations with linear constraints (`Fin.last ∉ S`) -/

def Anchored (n : ℕ) (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → Bool) :
    Finset (Equiv.Perm (Fin (n + 1))) :=
  univ.filter fun σ => σ (Fin.last n) = 0 ∧ ∀ i ∈ S, dirAdj (n + 1) (f i) (σ i) (σ (i + 1))

private theorem anchored_empty (n : ℕ) (f : Fin (n + 1) → Bool) :
    (Anchored n ∅ f).card = n.factorial := by
  have hcard : (Anchored n ∅ f).card = Fintype.card {σ : Equiv.Perm (Fin (n + 1)) // σ (Fin.last n) = 0} := by
    rw [Fintype.card_subtype]
    congr 1; ext σ; simp [Anchored]
  rw [hcard]
  let e : {σ : Equiv.Perm (Fin (n + 1)) // σ (Fin.last n) = 0} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        { toFun := fun x => ⟨(σ x.castSucc).val - 1, by
            have hne : σ x.castSucc ≠ 0 := by
              rw [← hσ]; exact σ.injective.ne (Fin.castSucc_lt_last x).ne
            have hpos : 0 < (σ x.castSucc).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
            omega⟩
          invFun := fun y => ⟨(σ.symm y.succ).val, by
            have hne : σ.symm y.succ ≠ Fin.last n := by
              intro h; have := congrArg σ h; rw [Equiv.apply_symm_apply, hσ] at this
              exact Fin.succ_ne_zero y this
            exact Fin.val_lt_last hne⟩
          left_inv := fun x => by
            apply Fin.ext
            have hne : σ x.castSucc ≠ 0 := by
              rw [← hσ]; exact σ.injective.ne (Fin.castSucc_lt_last x).ne
            have hpos : 0 < (σ x.castSucc).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
            have hmk : (⟨(σ x.castSucc).val - 1, by omega⟩ : Fin n).succ = σ x.castSucc := by
              apply Fin.ext; simp; omega
            simp [hmk]
          right_inv := fun y => by
            apply Fin.ext
            have hne : σ.symm y.succ ≠ Fin.last n := by
              intro h; have := congrArg σ h; rw [Equiv.apply_symm_apply, hσ] at this
              exact Fin.succ_ne_zero y this
            have hmk : (⟨(σ.symm y.succ).val, Fin.val_lt_last hne⟩ : Fin n).castSucc = σ.symm y.succ := by
              apply Fin.ext; rfl
            simp [hmk] }
      invFun := fun τ =>
        ⟨{ toFun := fun x => if hx : x = Fin.last n then 0 else (τ ⟨x.val, Fin.val_lt_last hx⟩).succ
           invFun := fun y => if hy : y = 0 then Fin.last n
             else (τ.symm ⟨y.val - 1, by
               have hpos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy (Fin.ext h))
               omega⟩).castSucc
           left_inv := fun x => by
             by_cases hx : x = Fin.last n
             · simp [hx]
             · simp only [hx, ↓reduceDIte, Fin.succ_ne_zero, Fin.val_succ, Nat.add_sub_cancel,
                 Fin.eta, Equiv.symm_apply_apply]
               apply Fin.ext; rfl
           right_inv := fun y => by
             by_cases hy : y = 0
             · simp [hy]
             · have hpos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy (Fin.ext h))
               simp only [hy, ↓reduceDIte, (Fin.castSucc_lt_last _).ne, Fin.val_castSucc,
                 Fin.eta, Equiv.apply_symm_apply]
               apply Fin.ext; simp; omega }, by simp⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; ext x
        by_cases hx : x = Fin.last n
        · simp [hx, hσ]
        · have hne : σ x ≠ 0 := by rw [← hσ]; exact σ.injective.ne hx
          have hpos : 0 < (σ x).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          simp [hx]; omega
      right_inv := fun τ => by
        ext x
        simp }
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

private theorem anchored_card_le :
    ∀ (n : ℕ) (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → Bool),
      Fin.last n ∉ S → (Anchored n S f).card ≤ (n - S.card).factorial := by
  intro n
  induction n with
  | zero =>
    intro S f hlast
    have hS : S = ∅ := by
      ext x; fin_cases x
      simpa only [Fin.zero_eta, Fin.last_zero, notMem_empty, iff_false] using hlast
    subst hS; simp [anchored_empty]
  | succ n ih =>
    intro S f hlast
    by_cases hEmpty : S = ∅
    · subst hEmpty; simp [anchored_empty]
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hEmpty
      let i₀ := S.min' hne
      have hi₀S : i₀ ∈ S := min'_mem S hne
      have hi₀_ne_last : i₀ ≠ Fin.last (n + 1) := fun e => hlast (e ▸ hi₀S)
      have hi₀_lt : i₀.val < n + 1 := Fin.val_lt_last hi₀_ne_last
      let i₀' : Fin (n + 1) := ⟨i₀.val, hi₀_lt⟩
      let S' : Finset (Fin (n + 1)) := univ.filter fun j => j.succ ∈ S.erase i₀
      let f' : Fin (n + 1) → Bool := fun j => f j.succ
      have hlast' : Fin.last n ∉ S' := by
        simp only [S', mem_filter, mem_univ, true_and, mem_erase, not_and]
        intro _ hmem
        exact hlast hmem
      have hcard' : S'.card = S.card - 1 := by
        have hbij : (S.erase i₀).card = S'.card := by
          refine card_bij (fun j hj => ⟨j.val - 1, by
            have hlt : j.val < n + 1 := Fin.val_lt_last (fun e => hlast (e ▸ (mem_erase.mp hj).2))
            omega⟩) ?_ ?_ ?_
          · intro j hj
            have hgt : i₀.val < j.val :=
              Fin.lt_def.mp (lt_of_le_of_ne (min'_le S j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm)
            simp only [S', mem_filter, mem_univ, true_and]
            convert hj using 1
            apply Fin.ext; simp; omega
          · intro j₁ hj₁ j₂ hj₂ heq
            have hgt₁ : i₀.val < j₁.val :=
              Fin.lt_def.mp (lt_of_le_of_ne (min'_le S j₁ (mem_erase.mp hj₁).2) (mem_erase.mp hj₁).1.symm)
            have hgt₂ : i₀.val < j₂.val :=
              Fin.lt_def.mp (lt_of_le_of_ne (min'_le S j₂ (mem_erase.mp hj₂).2) (mem_erase.mp hj₂).1.symm)
            have hv := congrArg Fin.val heq
            apply Fin.ext; dsimp at hv; omega
          · intro j hj
            rw [mem_filter] at hj
            exact ⟨j.succ, hj.2, Fin.ext (by simp)⟩
        rw [← hbij, card_erase_of_mem hi₀S]
      have hsub_le : (Anchored (n + 1) S f).card ≤ (Anchored n S' f').card := by
        refine card_le_card_of_injOn (contractPerm i₀) ?_ ?_
        · intro σ hσ
          rw [mem_coe, Anchored, mem_filter] at hσ
          obtain ⟨_, hσ0, hσS⟩ := hσ
          rw [mem_coe, Anchored, mem_filter]
          refine ⟨mem_univ _, ?_, ?_⟩
          · have hlast_eq : i₀.succAbove (Fin.last n) = Fin.last (n + 1) := by
              apply Fin.ext; rw [succAbove_val]; simp [show ¬(n < i₀.val) by omega]
            have hne0 : σ i₀ ≠ 0 := by rw [← hσ0]; exact σ.injective.ne hi₀_ne_last
            change delFin (σ i₀) (σ (i₀.succAbove (Fin.last n)))
              (fun e => Fin.succAbove_ne i₀ (Fin.last n) (σ.injective e)) = 0
            simp only [hlast_eq, hσ0]
            exact delFin_zero hne0
          · intro j hj
            rw [mem_filter] at hj
            have hjS : j.succ ∈ S := (mem_erase.mp hj.2).2
            have hjgt : i₀.val < j.succ.val :=
              Fin.lt_def.mp (lt_of_le_of_ne (min'_le S j.succ hjS) (mem_erase.mp hj.2).1.symm)
            rw [Fin.val_succ] at hjgt
            have hj_lt : j.val < n := Fin.val_lt_last (fun e => hlast' (e ▸ mem_filter.mpr ⟨mem_univ _, hj.2⟩))
            have hs1 : i₀.succAbove j = j.succ := by
              apply Fin.ext; rw [succAbove_val]; simp [show ¬(j.val < i₀.val) by omega]
            have hs2 : i₀.succAbove (j + 1) = j.succ + 1 := by
              apply Fin.ext; rw [succAbove_val, fin_add_one_val, fin_add_one_val]
              simp only [Fin.val_succ]; split_ifs <;> omega
            have hdir := hσS j.succ hjS
            have hne1 : σ (i₀.succAbove j) ≠ σ i₀ :=
              fun e => Fin.succAbove_ne i₀ j (σ.injective e)
            have hne2 : σ (i₀.succAbove (j + 1)) ≠ σ i₀ :=
              fun e => Fin.succAbove_ne i₀ (j + 1) (σ.injective e)
            have hdir' : dirAdj (n + 2) (f j.succ) (σ (i₀.succAbove j)) (σ (i₀.succAbove (j + 1))) := by
              rw [hs1, hs2]; exact hdir
            exact delFin_dirAdj (σ i₀) (σ (i₀.succAbove j)) (σ (i₀.succAbove (j + 1)))
              (f j.succ) hne1 hne2 hdir'
        · intro σ₁ hσ₁ σ₂ hσ₂ heq
          rw [mem_coe, Anchored, mem_filter] at hσ₁ hσ₂
          have hne₁ : σ₁ i₀ ≠ 0 := by rw [← hσ₁.2.1]; exact σ₁.injective.ne hi₀_ne_last
          have hne₂ : σ₂ i₀ ≠ 0 := by rw [← hσ₂.2.1]; exact σ₂.injective.ne hi₀_ne_last
          have hs_i0 : i₀.succAbove i₀' = i₀ + 1 := by
            apply Fin.ext; rw [succAbove_val, fin_add_one_val]
            simp only [i₀', lt_self_iff_false, ↓reduceIte]
            split_ifs <;> omega
          have heval : contractPerm i₀ σ₁ i₀' = contractPerm i₀ σ₂ i₀' := congrFun (congrArg DFunLike.coe heq) i₀'
          have hsucc_ne : i₀ + 1 ≠ i₀ := by
            intro e; have := congrArg Fin.val e; rw [fin_add_one_val] at this; split_ifs at this <;> omega
          have hne_p1 : σ₁ (i₀ + 1) ≠ σ₁ i₀ := σ₁.injective.ne hsucc_ne
          have hne_p2 : σ₂ (i₀ + 1) ≠ σ₂ i₀ := σ₂.injective.ne hsucc_ne
          have h1 := targetHeight_unique (f i₀) hne₁ hne_p1 (hσ₁.2.2 i₀ hi₀S)
          have h2 := targetHeight_unique (f i₀) hne₂ hne_p2 (hσ₂.2.2 i₀ hi₀S)
          have hval_eq : delFin (σ₁ i₀) (σ₁ (i₀ + 1)) hne_p1 = delFin (σ₂ i₀) (σ₂ (i₀ + 1)) hne_p2 := by
            simpa only [contractPerm, Equiv.coe_fn_mk, hs_i0] using heval
          have hh_eq : σ₁ i₀ = σ₂ i₀ := by rw [h1, h2, hval_eq]
          rw [← expand_contract i₀ σ₁, ← expand_contract i₀ σ₂, hh_eq, heq]
      have hposS : 1 ≤ S.card := card_pos.mpr hne
      calc
        (Anchored (n + 1) S f).card ≤ (Anchored n S' f').card := hsub_le
        _ ≤ (n - S'.card).factorial := ih S' f' hlast'
        _ = (n + 1 - S.card).factorial := by rw [hcard']; congr 1; omega

private theorem anchored_card_indep :
    ∀ (n : ℕ) (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → Bool),
      Fin.last n ∉ S → (∀ i ∈ S, i + 1 ∉ S) →
      (Anchored n S f).card = (n - S.card).factorial := by
  intro n
  induction n with
  | zero =>
    intro S f hlast _
    have hS : S = ∅ := by
      ext x; fin_cases x
      simpa only [Fin.zero_eta, Fin.last_zero, notMem_empty, iff_false] using hlast
    subst hS; simp [anchored_empty]
  | succ n ih =>
    intro S f hlast hind
    by_cases hEmpty : S = ∅
    · subst hEmpty; simp [anchored_empty]
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hEmpty
      let i₀ := S.min' hne
      have hi₀S : i₀ ∈ S := min'_mem S hne
      have hi₀_ne_last : i₀ ≠ Fin.last (n + 1) := fun e => hlast (e ▸ hi₀S)
      have hi₀_lt : i₀.val < n + 1 := Fin.val_lt_last hi₀_ne_last
      let i₀' : Fin (n + 1) := ⟨i₀.val, hi₀_lt⟩
      let S' : Finset (Fin (n + 1)) := univ.filter fun j => j.succ ∈ S.erase i₀
      let f' : Fin (n + 1) → Bool := fun j => f j.succ
      have hlast' : Fin.last n ∉ S' := by
        simp only [S', mem_filter, mem_univ, true_and, mem_erase, not_and]
        intro _ hmem; exact hlast hmem
      have hcard' : S'.card = S.card - 1 := by
        have hbij : (S.erase i₀).card = S'.card := by
          refine card_bij (fun j hj => ⟨j.val - 1, by
            have hlt : j.val < n + 1 := Fin.val_lt_last (fun e => hlast (e ▸ (mem_erase.mp hj).2))
            omega⟩) ?_ ?_ ?_
          · intro j hj
            have hgt : i₀.val < j.val :=
              Fin.lt_def.mp (lt_of_le_of_ne (min'_le S j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm)
            simp only [S', mem_filter, mem_univ, true_and]
            convert hj using 1; apply Fin.ext; simp; omega
          · intro j₁ hj₁ j₂ hj₂ heq
            have hgt₁ : i₀.val < j₁.val :=
              Fin.lt_def.mp (lt_of_le_of_ne (min'_le S j₁ (mem_erase.mp hj₁).2) (mem_erase.mp hj₁).1.symm)
            have hgt₂ : i₀.val < j₂.val :=
              Fin.lt_def.mp (lt_of_le_of_ne (min'_le S j₂ (mem_erase.mp hj₂).2) (mem_erase.mp hj₂).1.symm)
            have hv := congrArg Fin.val heq
            apply Fin.ext; dsimp at hv; omega
          · intro j hj
            rw [mem_filter] at hj
            exact ⟨j.succ, hj.2, Fin.ext (by simp)⟩
        rw [← hbij, card_erase_of_mem hi₀S]
      have hind' : ∀ j ∈ S', j + 1 ∉ S' := by
        intro j hj hj1
        rw [mem_filter] at hj hj1
        have hjS : j.succ ∈ S := (mem_erase.mp hj.2).2
        have hj1S : (j + 1).succ ∈ S := (mem_erase.mp hj1.2).2
        have hj_lt : j.val < n := Fin.val_lt_last (fun e => hlast' (e ▸ mem_filter.mpr ⟨mem_univ _, hj.2⟩))
        have hEq : (j + 1).succ = j.succ + 1 := by
          apply Fin.ext; rw [Fin.val_succ, fin_add_one_val, fin_add_one_val]
          have h1 : j.val + 1 < n + 1 := by omega
          have h2 : j.val + 1 + 1 < n + 2 := by omega
          simp [h1, h2]
        rw [hEq] at hj1S
        exact hind j.succ hjS hj1S
      have hge : (Anchored n S' f').card ≤ (Anchored (n + 1) S f).card := by
        refine card_le_card_of_injOn (fun σ' => expandPerm i₀ (targetHeight (f i₀) (σ' i₀')) σ') ?_ ?_
        · intro σ' hσ'
          rw [mem_coe, Anchored, mem_filter] at hσ'
          obtain ⟨_, hσ'0, hσ'S⟩ := hσ'
          let y := σ' i₀'
          let hh := targetHeight (f i₀) y
          have hh0 : hh ≠ 0 := targetHeight_ne_zero (f i₀) y
          rw [mem_coe, Anchored, mem_filter]
          refine ⟨mem_univ _, ?_, ?_⟩
          · have hlast_eq : delFin i₀ (Fin.last (n + 1)) hi₀_ne_last.symm = Fin.last n := by
              apply Fin.ext; rw [delFin_val]; simp [show ¬(n + 1 < i₀.val) by omega]
            simp only [expandPerm, Equiv.coe_fn_mk, hi₀_ne_last.symm, ↓reduceDIte, hlast_eq, hσ'0]
            exact succAbove_zero hh0
          · intro j hj
            by_cases hji : j = i₀
            · subst hji
              have hne_succ : i₀ + 1 ≠ i₀ := by
                intro e; have := congrArg Fin.val e; rw [fin_add_one_val] at this; split_ifs at this <;> omega
              have hdel_succ : delFin i₀ (i₀ + 1) hne_succ = i₀' := by
                apply Fin.ext; rw [delFin_val, fin_add_one_val]
                simp only [i₀']
                split_ifs <;> omega
              simp only [expandPerm, Equiv.coe_fn_mk, ↓reduceDIte, hne_succ, hdel_succ]
              exact targetHeight_dirAdj (f i₀) y
            · have hj_gt : i₀.val < j.val :=
                Fin.lt_def.mp (lt_of_le_of_ne (min'_le S j hj) (Ne.symm hji))
              have hj_ne_next : j ≠ i₀ + 1 := fun e => hind i₀ hi₀S (e ▸ hj)
              have hj_ge2 : i₀.val + 2 ≤ j.val := by
                have hnext_val : (i₀ + 1).val = i₀.val + 1 := by
                  rw [fin_add_one_val]; simp [show i₀.val + 1 < n + 2 by omega]
                have hne_v : j.val ≠ i₀.val + 1 := fun e => hj_ne_next (Fin.ext (by omega))
                omega
              have hj_lt_last : j.val < n + 1 := Fin.val_lt_last (fun e => hlast (e ▸ hj))
              let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
              have hj'mem : j' ∈ S' := by
                simp only [S', mem_filter, mem_univ, true_and, mem_erase]
                refine ⟨?_, ?_⟩
                · intro e; have := congrArg Fin.val e; simp [j'] at this; omega
                · convert hj using 1; apply Fin.ext; simp [j']; omega
              have hj1_ne : j + 1 ≠ i₀ := by
                intro e; have := congrArg Fin.val e; rw [fin_add_one_val] at this
                split_ifs at this <;> omega
              have hdel1 : delFin i₀ j hji = j' := by
                apply Fin.ext; rw [delFin_val]; simp [j', show ¬(j.val < i₀.val) by omega]
              have hdel2 : delFin i₀ (j + 1) hj1_ne = j' + 1 := by
                apply Fin.ext; rw [delFin_val, fin_add_one_val, fin_add_one_val]
                simp only [j']; split_ifs <;> omega
              have hne_a : y ≠ σ' j' := by
                intro e; have := σ'.injective e
                have := congrArg Fin.val this; simp [i₀', j'] at this; omega
              have hne_b : y ≠ σ' (j' + 1) := by
                intro e; have := σ'.injective e
                have := congrArg Fin.val this; rw [fin_add_one_val] at this
                simp only [i₀', j'] at this; split_ifs at this <;> omega
              have hf'eq : f' j' = f j := by
                dsimp only [f']; congr 1; apply Fin.ext; simp [j']; omega
              have hdir' := hσ'S j' hj'mem
              rw [hf'eq] at hdir'
              simp only [expandPerm, Equiv.coe_fn_mk, hji, hj1_ne, ↓reduceDIte, hdel1, hdel2]
              exact succAbove_dirAdj y (σ' j') (σ' (j' + 1)) hh (f j) hh0
                (targetHeight_adj_spec (f i₀) y) hne_a hne_b hdir'
        · intro σ₁' _ σ₂' _ heq
          have := congrArg (contractPerm i₀) heq
          simpa only [contract_expand] using this
      have hposS : 1 ≤ S.card := card_pos.mpr hne
      have hle := anchored_card_le (n + 1) S f hlast
      have heq_rec := ih S' f' hlast' hind'
      rw [hcard'] at heq_rec
      have heq_fac : n - (S.card - 1) = n + 1 - S.card := by omega
      rw [heq_fac] at heq_rec
      omega

/-! ### 4. Moment bounds for `bonfSum (edgeEvent N) k` -/

private def rotPosPerm {N : ℕ} [NeZero N] (r : Fin N) (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) :=
  (Equiv.addLeft r).trans σ

private def shiftHeightPerm {N : ℕ} [NeZero N] (c : Fin N) (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) :=
  σ.trans (Equiv.addRight c)

private theorem eventInter_card_eq_mul_anchored {n : ℕ} (S : Finset (Fin (n + 1)))
    (f : Fin (n + 1) → Bool) (r : Fin (n + 1)) :
    let shift : Fin (n + 1) := r + 1
    let S₀ : Finset (Fin (n + 1)) := S.image (· - shift)
    let f₀ : Fin (n + 1) → Bool := fun j => f (j + shift)
    (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
        ∀ i ∈ S, dirAdj (n + 1) (f i) (σ i) (σ (i + 1))).card =
      (n + 1) * (Anchored n S₀ f₀).card := by
  intro shift S₀ f₀
  have hlast1 : Fin.last n + (1 : Fin (n + 1)) = 0 := by
    apply Fin.ext; rw [fin_add_one_val]; simp
  have hlast_shift : Fin.last n + shift = r := by
    dsimp only [shift]
    calc Fin.last n + (r + 1) = r + (Fin.last n + 1) := by abel
      _ = r + 0 := by rw [hlast1]
      _ = r := add_zero r
  have hr1 : -shift + r = Fin.last n := by
    have := congrArg (· - shift) hlast_shift
    simpa [add_sub_cancel_right, sub_eq_add_neg, add_comm] using this.symm
  let E := univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
      ∀ i ∈ S, dirAdj (n + 1) (f i) (σ i) (σ (i + 1))
  have hbij : E.card = ((univ : Finset (Fin (n + 1))) ×ˢ Anchored n S₀ f₀).card := by
    refine card_bij (fun σ _ => (σ r, shiftHeightPerm (-σ r) (rotPosPerm shift σ))) ?_ ?_ ?_
    · intro σ hσ
      rw [mem_filter] at hσ
      rw [mem_product, Anchored, mem_filter]
      refine ⟨mem_univ _, mem_univ _, ?_, ?_⟩
      · simp [shiftHeightPerm, rotPosPerm, add_comm, hlast_shift]
      · intro j hj
        rcases mem_image.mp hj with ⟨i, hiS, rfl⟩
        have hij : (i - shift) + shift = i := sub_add_cancel i shift
        have hdir := hσ.2 i hiS
        dsimp only [f₀, shiftHeightPerm, rotPosPerm, Equiv.trans_apply, dirAdj] at hdir ⊢
        simp only [Equiv.coe_addLeft, Equiv.coe_addRight]
        have h1 : shift + (i - shift) = i := by abel
        have h2 : shift + (i - shift + 1) = i + 1 := by abel
        rw [hij, h1, h2]
        cases hf : f i <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdir ⊢ <;>
          (rw [hdir]; abel)
    · intro σ₁ _ σ₂ _ heq
      have hc : σ₁ r = σ₂ r := congrArg Prod.fst heq
      have hp := congrArg Prod.snd heq
      ext x
      have hx := congrFun (congrArg DFunLike.coe hp) (x - shift)
      dsimp only [shiftHeightPerm, rotPosPerm, Equiv.trans_apply] at hx
      simp only [Equiv.coe_addLeft, Equiv.coe_addRight] at hx
      have h1 : shift + (x - shift) = x := by abel
      rw [h1, hc] at hx
      exact congrArg Fin.val (add_right_cancel hx)
    · rintro ⟨c, τ⟩ hmem
      rw [mem_product, Anchored, mem_filter] at hmem
      obtain ⟨_, _, hτ0, hτS⟩ := hmem
      let σ := shiftHeightPerm c (rotPosPerm (-shift) τ)
      refine ⟨σ, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        intro i hiS
        have hdir := hτS (i - shift) (mem_image_of_mem _ hiS)
        have hij : (i - shift) + shift = i := sub_add_cancel i shift
        dsimp only [f₀, σ, shiftHeightPerm, rotPosPerm, Equiv.trans_apply, dirAdj] at hdir ⊢
        simp only [Equiv.coe_addLeft, Equiv.coe_addRight]
        rw [hij] at hdir
        have h1 : -shift + i = i - shift := by abel
        have h2 : -shift + (i + 1) = i - shift + 1 := by abel
        rw [h1, h2]
        cases hf : f i <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdir ⊢ <;>
          (rw [hdir]; abel)
      · apply Prod.ext
        · simp [σ, shiftHeightPerm, rotPosPerm, hr1, hτ0]
        · ext j
          dsimp only [σ, shiftHeightPerm, rotPosPerm, Equiv.trans_apply]
          simp only [Equiv.coe_addLeft, Equiv.coe_addRight]
          rw [hr1, hτ0, zero_add]
          have h1 : -shift + (shift + j) = j := by abel
          rw [h1]
          exact congrArg Fin.val (by abel : τ j + c + -c = τ j)
  rw [hbij, card_product, card_univ, Fintype.card_fin]

private theorem eventInter_card_le {n : ℕ} (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → Bool)
    (hSk : S.card < n + 1) :
    (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
        ∀ i ∈ S, dirAdj (n + 1) (f i) (σ i) (σ (i + 1))).card ≤
      (n + 1) * (n - S.card).factorial := by
  have hex : ∃ r : Fin (n + 1), r ∉ S := by
    by_contra! hall
    have hEq : S = univ := eq_univ_iff_forall.mpr hall
    rw [hEq, card_univ, Fintype.card_fin] at hSk
    omega
  obtain ⟨r, hr⟩ := hex
  rw [eventInter_card_eq_mul_anchored S f r]
  let shift : Fin (n + 1) := r + 1
  let S₀ : Finset (Fin (n + 1)) := S.image (· - shift)
  have hS₀card : S₀.card = S.card := card_image_of_injective S sub_left_injective
  have hlast0 : Fin.last n ∉ S₀ := by
    intro hmem
    rcases mem_image.mp hmem with ⟨x, hxS, hxe⟩
    have hlast1 : Fin.last n + (1 : Fin (n + 1)) = 0 := by
      apply Fin.ext; rw [fin_add_one_val]; simp
    have hx : x = r := by
      have : x = Fin.last n + shift := eq_add_of_sub_eq hxe
      rw [this]; dsimp only [shift]
      calc Fin.last n + (r + 1) = r + (Fin.last n + 1) := by abel
        _ = r + 0 := by rw [hlast1]
        _ = r := add_zero r
    exact hr (hx ▸ hxS)
  rw [← hS₀card]
  exact Nat.mul_le_mul_left (n + 1) (anchored_card_le n S₀ _ hlast0)

private theorem eventInter_card_indep {n : ℕ} (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → Bool)
    (hSk : S.card < n + 1) (hind : ∀ i ∈ S, i + 1 ∉ S) :
    (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
        ∀ i ∈ S, dirAdj (n + 1) (f i) (σ i) (σ (i + 1))).card =
      (n + 1) * (n - S.card).factorial := by
  have hex : ∃ r : Fin (n + 1), r ∉ S := by
    by_contra! hall
    have hEq : S = univ := eq_univ_iff_forall.mpr hall
    rw [hEq, card_univ, Fintype.card_fin] at hSk
    omega
  obtain ⟨r, hr⟩ := hex
  rw [eventInter_card_eq_mul_anchored S f r]
  let shift : Fin (n + 1) := r + 1
  let S₀ : Finset (Fin (n + 1)) := S.image (· - shift)
  have hS₀card : S₀.card = S.card := card_image_of_injective S sub_left_injective
  have hlast0 : Fin.last n ∉ S₀ := by
    intro hmem
    rcases mem_image.mp hmem with ⟨x, hxS, hxe⟩
    have hlast1 : Fin.last n + (1 : Fin (n + 1)) = 0 := by
      apply Fin.ext; rw [fin_add_one_val]; simp
    have hx : x = r := by
      have : x = Fin.last n + shift := eq_add_of_sub_eq hxe
      rw [this]; dsimp only [shift]
      calc Fin.last n + (r + 1) = r + (Fin.last n + 1) := by abel
        _ = r + 0 := by rw [hlast1]
        _ = r := add_zero r
    exact hr (hx ▸ hxS)
  have hind0 : ∀ j ∈ S₀, j + 1 ∉ S₀ := by
    intro j hj hj1
    rcases mem_image.mp hj with ⟨x, hxS, rfl⟩
    rcases mem_image.mp hj1 with ⟨y, hyS, hye⟩
    have hy : y = x + 1 := by
      have := congrArg (· + shift) hye
      simpa [sub_add_cancel, add_assoc, add_comm, add_left_comm] using this
    exact hind x hxS (hy ▸ hyS)
  rw [anchored_card_indep n S₀ _ hlast0 hind0, hS₀card]

/-- A subset `S ⊆ Fin N` is circularly independent if no two elements are cyclic neighbors. -/
def isIndep {N : ℕ} [NeZero N] (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, i + 1 ∉ S

private theorem indep_card_lower (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    ∀ k : ℕ, ∏ j ∈ range k, (N - 3 * j) ≤
      k.factorial * ((powersetCard k (univ : Finset (Fin N))).filter isIndep).card := by
  intro k
  induction k with
  | zero =>
    have hmem : (∅ : Finset (Fin N)) ∈ (powersetCard 0 (univ : Finset (Fin N))).filter isIndep := by
      simp [isIndep]
    have hpos : 1 ≤ ((powersetCard 0 (univ : Finset (Fin N))).filter isIndep).card :=
      card_pos.mpr ⟨∅, hmem⟩
    simpa using hpos
  | succ k ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    let I_k := (powersetCard k (univ : Finset (Fin N))).filter isIndep
    let I_s := (powersetCard (k + 1) (univ : Finset (Fin N))).filter isIndep
    have hstep : I_k.card * (N - 3 * k) ≤ (k + 1) * I_s.card := by
      let P := I_k.biUnion fun S =>
        ((univ.filter fun x : Fin N => x ∉ S ∧ x + 1 ∉ S ∧ x - 1 ∉ S).image fun x => (S, x))
      have hlow : I_k.card * (N - 3 * k) ≤ P.card := by
        rw [card_biUnion]
        · calc
            I_k.card * (N - 3 * k) = ∑ _S ∈ I_k, (N - 3 * k) := by simp
            _ ≤ ∑ S ∈ I_k, ((univ.filter fun x : Fin N => x ∉ S ∧ x + 1 ∉ S ∧ x - 1 ∉ S).image fun x => (S, x)).card := by
              refine sum_le_sum fun S hS => ?_
              rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
              have hScard : S.card = k := (mem_powersetCard.mp (mem_filter.mp hS).1).2
              let bad := S ∪ S.image (· - 1) ∪ S.image (· + 1)
              have hbad : bad.card ≤ 3 * k := by
                have h1 : (S ∪ S.image (· - 1)).card ≤ S.card + (S.image (· - 1)).card := card_union_le _ _
                have h2 : bad.card ≤ (S ∪ S.image (· - 1)).card + (S.image (· + 1)).card := card_union_le _ _
                have h3 : (S.image (· - 1)).card ≤ S.card := card_image_le
                have h4 : (S.image (· + 1)).card ≤ S.card := card_image_le
                omega
              have hcompl : (univ \ bad).card ≤ (univ.filter fun x : Fin N => x ∉ S ∧ x + 1 ∉ S ∧ x - 1 ∉ S).card := by
                refine card_le_card fun x hx => ?_
                rw [mem_sdiff] at hx
                rw [mem_filter]
                refine ⟨mem_univ _, ?_, ?_, ?_⟩
                · intro h; exact hx.2 (mem_union_left _ (mem_union_left _ h))
                · intro h
                  apply hx.2
                  refine mem_union_left _ (mem_union_right _ ?_)
                  exact mem_image.mpr ⟨x + 1, h, add_sub_cancel_right x 1⟩
                · intro h
                  apply hx.2
                  refine mem_union_right _ ?_
                  exact mem_image.mpr ⟨x - 1, h, sub_add_cancel x 1⟩
              have hsdiff : (univ \ bad).card = N - bad.card := by
                rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
              calc
                N - 3 * k ≤ N - bad.card := Nat.sub_le_sub_left hbad N
                _ = (univ \ bad).card := hsdiff.symm
                _ ≤ _ := hcompl
        · intro S₁ _ S₂ _ hne
          change Disjoint _ _
          rw [disjoint_left]
          intro p hp₁ hp₂
          rcases mem_image.mp hp₁ with ⟨_, _, rfl⟩
          rcases mem_image.mp hp₂ with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).1.symm
      have hup : P.card ≤ (k + 1) * I_s.card := by
        let Q := I_s.biUnion fun T => T.image fun x => (T.erase x, x)
        have hPQ : P ⊆ Q := by
          intro p hp
          rcases mem_biUnion.mp hp with ⟨S, hS, hpS⟩
          rcases mem_image.mp hpS with ⟨x, hx, rfl⟩
          rw [mem_filter] at hS hx
          obtain ⟨_, hxS, hx1, hx2⟩ := hx
          let T := insert x S
          have hT : T ∈ I_s := by
            rw [mem_filter, mem_powersetCard]
            refine ⟨⟨subset_univ _, by rw [card_insert_of_notMem hxS, (mem_powersetCard.mp hS.1).2]⟩, ?_⟩
            intro i hi hi1
            rcases mem_insert.mp hi with rfl | hiS
            · rcases mem_insert.mp hi1 with h1 | h2
              · exfalso
                have h10 : (1 : Fin N) = 0 := by
                  have := congrArg (· - i) h1
                  simpa using this
                have hv := congrArg Fin.val h10
                have hv1 : (1 : Fin N).val = 1 := by
                  change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
                rw [hv1] at hv
                simp at hv
              · exact hx1 h2
            · rcases mem_insert.mp hi1 with h1 | h2
              · exact hx2 (by rw [← h1]; simpa using hiS)
              · exact hS.2 i hiS h2
          exact mem_biUnion.mpr ⟨T, hT, mem_image.mpr ⟨x, mem_insert_self x S, by
            simp [T, erase_insert hxS]⟩⟩
        have hQcard : Q.card ≤ (k + 1) * I_s.card := by
          calc
            Q.card ≤ ∑ T ∈ I_s, (T.image fun x => (T.erase x, x)).card := card_biUnion_le
            _ ≤ ∑ T ∈ I_s, T.card := sum_le_sum fun T _ => card_image_le
            _ = ∑ _T ∈ I_s, (k + 1) := sum_congr rfl fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2
            _ = (k + 1) * I_s.card := by simp [mul_comm]
        exact (card_le_card hPQ).trans hQcard
      exact hlow.trans hup
    calc
      (∏ j ∈ range k, (N - 3 * j)) * (N - 3 * k)
        ≤ (k.factorial * I_k.card) * (N - 3 * k) := Nat.mul_le_mul_right _ ih
      _ = k.factorial * (I_k.card * (N - 3 * k)) := by ring
      _ ≤ k.factorial * ((k + 1) * I_s.card) := Nat.mul_le_mul_left _ hstep
      _ = (k + 1) * k.factorial * I_s.card := by ring

/-! ### 5. Upper and lower bounds on `bonfSum (edgeEvent N) k` -/

private def graphOf {N : ℕ} (S U : Finset (Fin N)) : Finset (Fin N × Bool) :=
  S.image fun i => (i, decide (i ∈ U))

private theorem graphOf_card {N : ℕ} (S U : Finset (Fin N)) :
    (graphOf S U).card = S.card :=
  card_image_of_injective S fun _ _ h => (Prod.mk.inj h).1

private theorem graphOf_inj {N : ℕ} {S₁ U₁ S₂ U₂ : Finset (Fin N)}
    (hU₁ : U₁ ⊆ S₁) (hU₂ : U₂ ⊆ S₂) (heq : graphOf S₁ U₁ = graphOf S₂ U₂) :
    S₁ = S₂ ∧ U₁ = U₂ := by
  have hS : S₁ = S₂ := by
    ext i
    constructor <;> intro hi
    · have : (i, decide (i ∈ U₁)) ∈ graphOf S₂ U₂ := heq ▸ mem_image_of_mem _ hi
      rcases mem_image.mp this with ⟨j, hj, hji⟩
      exact (Prod.mk.inj hji).1 ▸ hj
    · have : (i, decide (i ∈ U₂)) ∈ graphOf S₁ U₁ := heq.symm ▸ mem_image_of_mem _ hi
      rcases mem_image.mp this with ⟨j, hj, hji⟩
      exact (Prod.mk.inj hji).1 ▸ hj
  refine ⟨hS, ?_⟩
  subst hS
  ext i
  constructor <;> intro hi
  · have hmem : (i, true) ∈ graphOf S₁ U₂ := by
      rw [← heq]; exact mem_image.mpr ⟨i, hU₁ hi, by simp [hi]⟩
    rcases mem_image.mp hmem with ⟨j, _, hji⟩
    have h1 := (Prod.mk.inj hji).1
    have h2 := (Prod.mk.inj hji).2
    subst h1; simpa using h2
  · have hmem : (i, true) ∈ graphOf S₁ U₁ := by
      rw [heq]; exact mem_image.mpr ⟨i, hU₂ hi, by simp [hi]⟩
    rcases mem_image.mp hmem with ⟨j, _, hji⟩
    have h1 := (Prod.mk.inj hji).1
    have h2 := (Prod.mk.inj hji).2
    subst h1; simpa using h2

private theorem bonfSum_edge_upper {n k : ℕ} (hN : 3 ≤ n + 1) (hk : k < n + 1) :
    bonfSum (edgeEvent (n + 1)) k ≤ 2 ^ k * (n + 1).choose k * ((n + 1) * (n - k).factorial) := by
  unfold bonfSum
  let validT := (powersetCard k (univ : Finset (Fin (n + 1) × Bool))).filter
    fun T => ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 → e₁ = e₂
  have hdrop : ∑ T ∈ powersetCard k (univ : Finset (Fin (n + 1) × Bool)),
      (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ e ∈ T, σ ∈ edgeEvent (n + 1) e).card =
      ∑ T ∈ validT, (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ e ∈ T, σ ∈ edgeEvent (n + 1) e).card := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro T hT hnot
    rw [card_eq_zero, filter_eq_empty_iff]
    intro σ _ hall
    apply hnot
    rw [mem_filter]
    refine ⟨hT, ?_⟩
    rintro ⟨i, b₁⟩ h₁ ⟨j, b₂⟩ h₂ hij
    dsimp only at hij
    subst hij
    have he₁ := (mem_filter.mp (hall _ h₁)).2
    have he₂ := (mem_filter.mp (hall _ h₂)).2
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; exact add_one_ne_sub_one hN (σ i) (he₁.symm.trans he₂)
    · exfalso; exact add_one_ne_sub_one hN (σ i) (he₂.symm.trans he₁)
    · rfl
  rw [hdrop]
  have hterm : ∀ T ∈ validT,
      (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ e ∈ T, σ ∈ edgeEvent (n + 1) e).card ≤
        (n + 1) * (n - k).factorial := by
    intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨_, hTcard⟩, huniq⟩ := hT
    let S := T.image Prod.fst
    let f : Fin (n + 1) → Bool := fun i => decide ((i, true) ∈ T)
    have hScard : S.card = k := by
      rw [← hTcard]
      exact card_image_of_injOn fun e₁ h₁ e₂ h₂ eq => huniq e₁ h₁ e₂ h₂ eq
    have heqSet : (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ e ∈ T, σ ∈ edgeEvent (n + 1) e) =
        univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ i ∈ S, dirAdj (n + 1) (f i) (σ i) (σ (i + 1)) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, edgeEvent]
      constructor
      · intro h i hi
        rcases mem_image.mp hi with ⟨⟨j, b⟩, hjb, rfl⟩
        have hb : f j = b := by
          cases b
          · simp only [f, decide_eq_false_iff_not]
            intro ht
            have := huniq (j, true) ht (j, false) hjb rfl
            simp at this
          · simp [f, hjb]
        rw [hb]; exact h (j, b) hjb
      · rintro h ⟨j, b⟩ hjb
        have hdir := h j (mem_image.mpr ⟨(j, b), hjb, rfl⟩)
        have hb : f j = b := by
          cases b
          · simp only [f, decide_eq_false_iff_not]
            intro ht
            have := huniq (j, true) ht (j, false) hjb rfl
            simp at this
          · simp [f, hjb]
        rwa [hb] at hdir
    rw [heqSet, ← hScard]
    exact eventInter_card_le S f (by omega)
  have hvalidCard : validT.card ≤ 2 ^ k * (n + 1).choose k := by
    let pairs := (powersetCard k (univ : Finset (Fin (n + 1)))).sigma fun S => powerset S
    have hle : validT.card ≤ pairs.card := by
      refine card_le_card_of_injOn (fun T => ⟨T.image Prod.fst, (T.filter (·.2 = true)).image Prod.fst⟩) ?_ ?_
      · intro T hT
        rw [mem_coe, mem_filter, mem_powersetCard] at hT
        rw [mem_coe, mem_sigma, mem_powersetCard, mem_powerset]
        refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
        · rw [← hT.1.2]
          exact card_image_of_injOn fun e₁ h₁ e₂ h₂ eq => hT.2 e₁ h₁ e₂ h₂ eq
        · exact image_subset_image (filter_subset _ _)
      · intro T₁ h₁ T₂ h₂ heq
        rw [mem_coe, mem_filter] at h₁ h₂
        have hS : T₁.image Prod.fst = T₂.image Prod.fst := congrArg Sigma.fst heq
        have hU : (T₁.filter (·.2 = true)).image Prod.fst = (T₂.filter (·.2 = true)).image Prod.fst := by
          have := congrArg Sigma.snd heq
          simpa using this
        ext ⟨i, b⟩
        constructor <;> intro hm
        · have hi : i ∈ T₂.image Prod.fst := hS ▸ mem_image.mpr ⟨(i, b), hm, rfl⟩
          rcases mem_image.mp hi with ⟨⟨j, b'⟩, hj, rfl⟩
          have hbb' : b = b' := by
            cases b <;> cases b'
            · rfl
            · exfalso
              have : j ∈ (T₁.filter (·.2 = true)).image Prod.fst :=
                hU ▸ mem_image.mpr ⟨(j, true), mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
              rcases mem_image.mp this with ⟨⟨j', b''⟩, hj', rfl⟩
              rw [mem_filter] at hj'
              have hEq := h₁.2 (j', false) hm (j', b'') hj'.1 rfl
              cases hEq; exact Bool.noConfusion hj'.2
            · exfalso
              have : j ∈ (T₂.filter (·.2 = true)).image Prod.fst :=
                hU ▸ mem_image.mpr ⟨(j, true), mem_filter.mpr ⟨hm, rfl⟩, rfl⟩
              rcases mem_image.mp this with ⟨⟨j', b''⟩, hj', rfl⟩
              rw [mem_filter] at hj'
              have hEq := h₂.2 (j', false) hj (j', b'') hj'.1 rfl
              cases hEq; exact Bool.noConfusion hj'.2
            · rfl
          rwa [hbb']
        · have hi : i ∈ T₁.image Prod.fst := hS.symm ▸ mem_image.mpr ⟨(i, b), hm, rfl⟩
          rcases mem_image.mp hi with ⟨⟨j, b'⟩, hj, rfl⟩
          have hbb' : b = b' := by
            cases b <;> cases b'
            · rfl
            · exfalso
              have : j ∈ (T₂.filter (·.2 = true)).image Prod.fst :=
                hU ▸ mem_image.mpr ⟨(j, true), mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
              rcases mem_image.mp this with ⟨⟨j', b''⟩, hj', rfl⟩
              rw [mem_filter] at hj'
              have hEq := h₂.2 (j', false) hm (j', b'') hj'.1 rfl
              cases hEq; exact Bool.noConfusion hj'.2
            · exfalso
              have : j ∈ (T₁.filter (·.2 = true)).image Prod.fst :=
                hU.symm ▸ mem_image.mpr ⟨(j, true), mem_filter.mpr ⟨hm, rfl⟩, rfl⟩
              rcases mem_image.mp this with ⟨⟨j', b''⟩, hj', rfl⟩
              rw [mem_filter] at hj'
              have hEq := h₁.2 (j', false) hj (j', b'') hj'.1 rfl
              cases hEq; exact Bool.noConfusion hj'.2
            · rfl
          rwa [hbb']
    have hpcard : pairs.card = 2 ^ k * (n + 1).choose k := by
      rw [card_sigma]
      calc
        ∑ S ∈ powersetCard k (univ : Finset (Fin (n + 1))), (powerset S).card
          = ∑ _S ∈ powersetCard k (univ : Finset (Fin (n + 1))), 2 ^ k := by
            refine sum_congr rfl fun S hS => ?_
            rw [card_powerset, (mem_powersetCard.mp hS).2]
        _ = (powersetCard k (univ : Finset (Fin (n + 1)))).card * 2 ^ k := by simp
        _ = 2 ^ k * (n + 1).choose k := by rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm]
    exact hle.trans_eq hpcard
  calc
    ∑ T ∈ validT, (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ e ∈ T, σ ∈ edgeEvent (n + 1) e).card
      ≤ ∑ _T ∈ validT, ((n + 1) * (n - k).factorial) := sum_le_sum hterm
    _ = validT.card * ((n + 1) * (n - k).factorial) := by simp
    _ ≤ 2 ^ k * (n + 1).choose k * ((n + 1) * (n - k).factorial) := Nat.mul_le_mul_right _ hvalidCard

private theorem bonfSum_edge_lower {n k : ℕ} (hk : k < n + 1) :
    2 ^ k * ((powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep).card *
        ((n + 1) * (n - k).factorial) ≤
      bonfSum (edgeEvent (n + 1)) k := by
  unfold bonfSum
  let indepPairs := ((powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep).sigma fun S => powerset S
  let indepT := indepPairs.image fun p => graphOf p.1 p.2
  have hsub : indepT ⊆ powersetCard k (univ : Finset (Fin (n + 1) × Bool)) := by
    intro T hT
    rcases mem_image.mp hT with ⟨⟨S, U⟩, hp, rfl⟩
    rw [mem_sigma, mem_filter, mem_powersetCard, mem_powerset] at hp
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [graphOf_card, hp.1.1.2]⟩
  have hcardT : indepT.card = 2 ^ k * ((powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep).card := by
    rw [card_image_of_injOn]
    · rw [card_sigma]
      calc
        ∑ S ∈ (powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep, (powerset S).card
          = ∑ _S ∈ (powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep, 2 ^ k := by
            refine sum_congr rfl fun S hS => ?_
            rw [card_powerset, (mem_powersetCard.mp (mem_filter.mp hS).1).2]
        _ = 2 ^ k * ((powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep).card := by
            simp [mul_comm]
    · rintro ⟨S₁, U₁⟩ h₁ ⟨S₂, U₂⟩ h₂ heq
      rw [mem_coe, mem_sigma, mem_powerset] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := graphOf_inj h₁.2 h₂.2 heq
      rfl
  have hterm : ∀ T ∈ indepT,
      (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ e ∈ T, σ ∈ edgeEvent (n + 1) e).card =
        (n + 1) * (n - k).factorial := by
    intro T hT
    rcases mem_image.mp hT with ⟨⟨S, U⟩, hp, rfl⟩
    rw [mem_sigma, mem_filter, mem_powersetCard, mem_powerset] at hp
    have hScard : S.card = k := hp.1.1.2
    have heqSet : (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
          ∀ e ∈ graphOf S U, σ ∈ edgeEvent (n + 1) e) =
        univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
          ∀ i ∈ S, dirAdj (n + 1) (decide (i ∈ U)) (σ i) (σ (i + 1)) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, edgeEvent, graphOf, mem_image, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
    rw [heqSet, ← hScard]
    exact eventInter_card_indep S (fun i => decide (i ∈ U)) (by omega) hp.1.2
  calc
    2 ^ k * ((powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep).card *
        ((n + 1) * (n - k).factorial)
      = indepT.card * ((n + 1) * (n - k).factorial) := by rw [hcardT]
    _ = ∑ _T ∈ indepT, ((n + 1) * (n - k).factorial) := by simp
    _ = ∑ T ∈ indepT, (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
          ∀ e ∈ T, σ ∈ edgeEvent (n + 1) e).card := (sum_congr rfl hterm).symm
    _ ≤ _ := sum_le_sum_of_subset hsub

/-! ### 6. Real-valued moment error bounds and convergence to `Real.exp (-2)` -/

private theorem bonfProb_upper {n k : ℕ} (hN : 3 ≤ n + 1) (hk : k < n + 1) :
    (bonfSum (edgeEvent (n + 1)) k : ℝ) / ((n + 1).factorial : ℝ) ≤
      (2 : ℝ) ^ k / (k.factorial : ℝ) * ((n + 1 : ℝ) / ((n + 1 : ℝ) - k)) := by
  have hfacPos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hkfacPos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hsubPos : (0 : ℝ) < (n + 1 : ℝ) - k := by
    have : (k : ℝ) < (n + 1 : ℝ) := by exact_mod_cast hk
    linarith
  have hnat := bonfSum_edge_upper (n := n) (k := k) hN hk
  have hreal : (bonfSum (edgeEvent (n + 1)) k : ℝ) ≤
      (2 : ℝ) ^ k * ((n + 1).choose k : ℝ) * ((n + 1 : ℝ) * ((n - k).factorial : ℝ)) := by
    exact_mod_cast hnat
  have hchoose : ((n + 1).choose k : ℝ) * (k.factorial : ℝ) * ((n + 1 - k).factorial : ℝ) =
      ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
  have hstep : ((n + 1 - k).factorial : ℝ) = ((n + 1 : ℝ) - k) * ((n - k).factorial : ℝ) := by
    have heq : n + 1 - k = (n - k) + 1 := by omega
    rw [heq, Nat.factorial_succ]
    push_cast
    have hk' : k ≤ n := by omega
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk'
    rw [hcast]
    ring
  have hident : ((n + 1).choose k : ℝ) * ((n + 1 : ℝ) * ((n - k).factorial : ℝ)) /
      ((n + 1).factorial : ℝ) = (n + 1 : ℝ) / ((k.factorial : ℝ) * ((n + 1 : ℝ) - k)) := by
    rw [div_eq_div_iff hfacPos.ne' (mul_ne_zero hkfacPos.ne' hsubPos.ne')]
    rw [← hchoose, hstep]
    ring
  calc
    (bonfSum (edgeEvent (n + 1)) k : ℝ) / ((n + 1).factorial : ℝ)
      ≤ (2 : ℝ) ^ k * (((n + 1).choose k : ℝ) * ((n + 1 : ℝ) * ((n - k).factorial : ℝ)) /
          ((n + 1).factorial : ℝ)) := by
        rw [div_le_iff₀ hfacPos]
        calc
          (bonfSum (edgeEvent (n + 1)) k : ℝ)
            ≤ (2 : ℝ) ^ k * ((n + 1).choose k : ℝ) * ((n + 1 : ℝ) * ((n - k).factorial : ℝ)) := hreal
          _ = (2 : ℝ) ^ k * (((n + 1).choose k : ℝ) * ((n + 1 : ℝ) * ((n - k).factorial : ℝ)) /
                ((n + 1).factorial : ℝ)) * ((n + 1).factorial : ℝ) := by
              field_simp [hfacPos.ne']
    _ = (2 : ℝ) ^ k / (k.factorial : ℝ) * ((n + 1 : ℝ) / ((n + 1 : ℝ) - k)) := by
        rw [hident]; field_simp [hkfacPos.ne', hsubPos.ne']

private theorem one_sub_sum_le_prod {k : ℕ} (a : ℕ → ℝ)
    (ha0 : ∀ j < k, 0 ≤ a j) (ha1 : ∀ j < k, a j ≤ 1) :
    1 - ∑ j ∈ range k, a j ≤ ∏ j ∈ range k, (1 - a j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, prod_range_succ]
    have hprev := ih (fun j hj => ha0 j (by omega)) (fun j hj => ha1 j (by omega))
    have h0 : 0 ≤ a k := ha0 k (by omega)
    have h1 : 0 ≤ 1 - a k := by linarith [ha1 k (by omega)]
    have hsum0 : 0 ≤ ∑ j ∈ range k, a j := sum_nonneg fun j hj => ha0 j (by have := mem_range.mp hj; omega)
    nlinarith

private theorem fallFac_mul_le_pow (n k : ℕ) :
    (n + 1).factorial ≤ (n + 1) ^ k * ((n + 1) * (n - k).factorial) := by
  induction k with
  | zero =>
    simp [Nat.factorial_succ]
  | succ k ih =>
    by_cases hkn : k + 1 ≤ n
    · have hfac : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
        have : n - k = (n - (k + 1)) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hle : n - k ≤ n + 1 := by omega
      calc
        (n + 1).factorial ≤ (n + 1) ^ k * ((n + 1) * (n - k).factorial) := ih
        _ = (n + 1) ^ k * (n - k) * ((n + 1) * (n - (k + 1)).factorial) := by rw [hfac]; ring
        _ ≤ (n + 1) ^ k * (n + 1) * ((n + 1) * (n - (k + 1)).factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
        _ = (n + 1) ^ (k + 1) * ((n + 1) * (n - (k + 1)).factorial) := by rw [pow_succ]
    · have h0 : n - (k + 1) = 0 := by omega
      have h1 : n - k = 0 ∨ n - k = 1 := by omega
      have hfac : (n - k).factorial = (n - (k + 1)).factorial := by
        rcases h1 with h | h <;> simp [h0, h]
      calc
        (n + 1).factorial ≤ (n + 1) ^ k * ((n + 1) * (n - k).factorial) := ih
        _ ≤ (n + 1) ^ k * (n + 1) * ((n + 1) * (n - (k + 1)).factorial) := by
          rw [hfac]
          have : 1 ≤ n + 1 := by omega
          calc (n + 1) ^ k * ((n + 1) * (n - (k + 1)).factorial)
              = (n + 1) ^ k * 1 * ((n + 1) * (n - (k + 1)).factorial) := by ring
            _ ≤ (n + 1) ^ k * (n + 1) * ((n + 1) * (n - (k + 1)).factorial) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
        _ = (n + 1) ^ (k + 1) * ((n + 1) * (n - (k + 1)).factorial) := by rw [pow_succ]

private theorem bonfProb_lower {n k : ℕ} (hN : 3 ≤ n + 1) (h3k : 3 * k ≤ n + 1) :
    (2 : ℝ) ^ k / (k.factorial : ℝ) * (1 - 3 * (k : ℝ) ^ 2 / (2 * (n + 1 : ℝ))) ≤
      (bonfSum (edgeEvent (n + 1)) k : ℝ) / ((n + 1).factorial : ℝ) := by
  have hk : k < n + 1 := by omega
  have hNpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hkfacPos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hfacPos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have h1 := bonfSum_edge_lower (n := n) (k := k) hk
  have h2 := indep_card_lower (n + 1) (by omega) k
  have h3 := fallFac_mul_le_pow n k
  have hnat : 2 ^ k * (∏ j ∈ range k, ((n + 1) - 3 * j)) * ((n + 1) * (n - k).factorial) ≤
      k.factorial * bonfSum (edgeEvent (n + 1)) k := by
    calc
      2 ^ k * (∏ j ∈ range k, ((n + 1) - 3 * j)) * ((n + 1) * (n - k).factorial)
        ≤ 2 ^ k * (k.factorial * ((powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep).card) *
            ((n + 1) * (n - k).factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = k.factorial * (2 ^ k * ((powersetCard k (univ : Finset (Fin (n + 1)))).filter isIndep).card *
            ((n + 1) * (n - k).factorial)) := by ring
      _ ≤ k.factorial * bonfSum (edgeEvent (n + 1)) k := Nat.mul_le_mul_left _ h1
  have hprod_real : ((∏ j ∈ range k, ((n + 1) - 3 * j) : ℕ) : ℝ) =
      (n + 1 : ℝ) ^ k * ∏ j ∈ range k, (1 - 3 * (j : ℝ) / (n + 1 : ℝ)) := by
    rw [Nat.cast_prod]
    have hpow : (n + 1 : ℝ) ^ k = ∏ _j ∈ range k, (n + 1 : ℝ) := by simp
    rw [hpow, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hjlt : j < k := mem_range.mp hj
    have hle : 3 * j ≤ n + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    field_simp [hNpos.ne']
  have hsum_j : ∑ j ∈ range k, (3 * (j : ℝ) / (n + 1 : ℝ)) ≤ 3 * (k : ℝ) ^ 2 / (2 * (n + 1 : ℝ)) := by
    have htri : (∑ j ∈ range k, (j : ℝ)) * 2 ≤ (k : ℝ) ^ 2 := by
      have hnatTri : ∀ m : ℕ, (∑ j ∈ range m, j) * 2 = m * (m - 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ, add_mul, ih]
          cases m
          · simp
          · simp; ring
      have hle : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have hr : (∑ j ∈ range k, (j : ℝ)) * 2 ≤ (k : ℝ) * k := by
        have := (Nat.cast_le (α := ℝ)).mpr ((hnatTri k).le.trans hle)
        simpa [Nat.cast_sum] using this
      nlinarith
    calc
      ∑ j ∈ range k, (3 * (j : ℝ) / (n + 1 : ℝ))
        = (3 / (n + 1 : ℝ)) * ∑ j ∈ range k, (j : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ (3 / (n + 1 : ℝ)) * ((k : ℝ) ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3 * (k : ℝ) ^ 2 / (2 * (n + 1 : ℝ)) := by field_simp [hNpos.ne']
  have hprod_ge : 1 - 3 * (k : ℝ) ^ 2 / (2 * (n + 1 : ℝ)) ≤
      ∏ j ∈ range k, (1 - 3 * (j : ℝ) / (n + 1 : ℝ)) := by
    have hber := one_sub_sum_le_prod (k := k) (fun j => 3 * (j : ℝ) / (n + 1 : ℝ))
      (fun j _ => by positivity)
      (fun j hj => by
        rw [div_le_one hNpos]
        exact_mod_cast (show 3 * j ≤ n + 1 by omega))
    linarith
  have hreal_nat : (2 : ℝ) ^ k * ((∏ j ∈ range k, ((n + 1) - 3 * j) : ℕ) : ℝ) *
      ((n + 1 : ℝ) * ((n - k).factorial : ℝ)) ≤
      (k.factorial : ℝ) * (bonfSum (edgeEvent (n + 1)) k : ℝ) := by
    exact_mod_cast hnat
  have h3_real : ((n + 1).factorial : ℝ) ≤
      (n + 1 : ℝ) ^ k * ((n + 1 : ℝ) * ((n - k).factorial : ℝ)) := by
    exact_mod_cast h3
  have hprod_nonneg : 0 ≤ ∏ j ∈ range k, (1 - 3 * (j : ℝ) / (n + 1 : ℝ)) :=
    prod_nonneg fun j hj => by
      have hjlt : j < k := mem_range.mp hj
      have : 3 * (j : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (show 3 * j ≤ n + 1 by omega)
      rw [sub_nonneg, div_le_one hNpos]; exact this
  have hstep1 : (2 : ℝ) ^ k * (1 - 3 * (k : ℝ) ^ 2 / (2 * (n + 1 : ℝ))) * ((n + 1).factorial : ℝ) ≤
      (k.factorial : ℝ) * (bonfSum (edgeEvent (n + 1)) k : ℝ) := by
    calc
      (2 : ℝ) ^ k * (1 - 3 * (k : ℝ) ^ 2 / (2 * (n + 1 : ℝ))) * ((n + 1).factorial : ℝ)
        ≤ (2 : ℝ) ^ k * (∏ j ∈ range k, (1 - 3 * (j : ℝ) / (n + 1 : ℝ))) * ((n + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_ge (by positivity)) hfacPos.le
      _ ≤ (2 : ℝ) ^ k * (∏ j ∈ range k, (1 - 3 * (j : ℝ) / (n + 1 : ℝ))) *
            ((n + 1 : ℝ) ^ k * ((n + 1 : ℝ) * ((n - k).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left h3_real (mul_nonneg (by positivity) hprod_nonneg)
      _ = (2 : ℝ) ^ k * ((∏ j ∈ range k, ((n + 1) - 3 * j) : ℕ) : ℝ) *
            ((n + 1 : ℝ) * ((n - k).factorial : ℝ)) := by rw [hprod_real]; ring
      _ ≤ (k.factorial : ℝ) * (bonfSum (edgeEvent (n + 1)) k : ℝ) := hreal_nat
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hkfacPos hfacPos]
  linarith

/-! ### 7. Elementary numerical tail bounds and `Real.exp (-2)` convergence -/

private theorem pow8_le_even_fac : ∀ r : ℕ, 5 ≤ r → 8 ^ r ≤ (2 * r).factorial := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ, show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : 8 ≤ (2 * r + 2) * (2 * r + 1) := by nlinarith
    calc
      8 ^ r * 8 ≤ (2 * r).factorial * ((2 * r + 2) * (2 * r + 1)) := Nat.mul_le_mul ih h1
      _ = (2 * r + 1 + 1) * ((2 * r + 1) * (2 * r).factorial) := by ring

private theorem six_mul_le_pow2 : ∀ r : ℕ, 7 ≤ r → 6 * r ≤ 2 ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
    rw [hsub, pow_succ]
    omega

private theorem clog2_bound {N : ℕ} (hN : 64 ≤ N) :
    6 ≤ Nat.clog 2 N ∧ 3 * (2 * Nat.clog 2 N) ≤ N ∧ N ≤ 2 ^ Nat.clog 2 N := by
  set r := Nat.clog 2 N
  have hle : N ≤ 2 ^ r := Nat.le_pow_clog (by decide) N
  have hr6 : 6 ≤ r := by
    by_contra hlt
    have : r ≤ 5 := by omega
    have hpow : 2 ^ r ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) this
    omega
  refine ⟨hr6, ?_, hle⟩
  by_cases h6 : r = 6
  · omega
  · have hr7 : 7 ≤ r := by omega
    have hlt : 2 ^ (r - 1) < N := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < N)
    have h6r := six_mul_le_pow2 r hr7
    omega

private theorem exp_neg2_taylor_bound {K : ℕ} (hK : 4 ≤ K) :
    |Real.exp (-2) - ∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ)| ≤
      (2 : ℝ) ^ K / (K.factorial : ℝ) := by
  have hx : ‖((-2 : ℝ) : ℂ)‖ / ((K + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h2, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    push_cast; linarith
  have hb := Complex.exp_bound' (x := ((-2 : ℝ) : ℂ)) (n := K + 1) hx
  have hre : (Complex.exp ((-2 : ℝ) : ℂ) - ∑ k ∈ range (K + 1), ((-2 : ℝ) : ℂ) ^ k / (k.factorial : ℂ)).re =
      Real.exp (-2) - ∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [Complex.sub_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.re_sum]
    congr 1; refine sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have habs : |Real.exp (-2) - ∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ)| ≤
      (2 : ℝ) ^ (K + 1) / ((K + 1).factorial : ℝ) * 2 := by
    rw [← hre]
    calc
      |(Complex.exp ((-2 : ℝ) : ℂ) - ∑ k ∈ range (K + 1), ((-2 : ℝ) : ℂ) ^ k / (k.factorial : ℂ)).re|
        ≤ ‖Complex.exp ((-2 : ℝ) : ℂ) - ∑ k ∈ range (K + 1), ((-2 : ℝ) : ℂ) ^ k / (k.factorial : ℂ)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖((-2 : ℝ) : ℂ)‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * 2 := hb
      _ = (2 : ℝ) ^ (K + 1) / ((K + 1).factorial : ℝ) * 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  refine habs.trans ?_
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hKpos : (0 : ℝ) < (K.factorial : ℝ) := by positivity
  have hK1 : (5 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hstep : (2 : ℝ) ^ K * 2 / (((K : ℝ) + 1) * (K.factorial : ℝ)) * 2 =
      ((2 : ℝ) ^ K / (K.factorial : ℝ)) * (4 / ((K : ℝ) + 1)) := by
    field_simp [hKpos.ne', (show (K : ℝ) + 1 ≠ 0 by linarith)]; norm_num
  rw [hstep]
  exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by linarith)]; linarith)

private theorem weight_tail_bound :
    ∀ k : ℕ, 6 ≤ k → (k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 4 / (2 : ℝ) ^ (k - 6) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsub : k + 1 - 6 = (k - 6) + 1 := by omega
    rw [hfac, hsub, pow_succ (2 : ℝ) k, pow_succ (2 : ℝ) (k - 6)]
    have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have hfacPos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hratio : ((k : ℝ) + 1) ^ 2 * 2 / ((k : ℝ) + 1) ≤ (k : ℝ) ^ 2 / 2 := by
      have h1 : ((k : ℝ) + 1) ^ 2 * 2 / ((k : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by field_simp
      rw [h1]; nlinarith
    calc
      ((k + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ k * 2) / (((k : ℝ) + 1) * (k.factorial : ℝ))
        = (((k : ℝ) + 1) ^ 2 * 2 / ((k : ℝ) + 1)) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) := by
          push_cast; field_simp [hfacPos.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]
      _ ≤ ((k : ℝ) ^ 2 / 2) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ((k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ)) / 2 := by ring
      _ ≤ (4 / (2 : ℝ) ^ (k - 6)) / 2 := by linarith
      _ = 4 / ((2 : ℝ) ^ (k - 6) * 2) := by ring

private theorem weight_sum_bound (K : ℕ) :
    ∑ k ∈ range (K + 1), (k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 48 := by
  have hgeom : ∀ m : ℕ, ∑ j ∈ range m, (4 : ℝ) / (2 : ℝ) ^ j ≤ 8 := by
    intro m
    have hinv : ∑ j ∈ range m, (4 : ℝ) / (2 : ℝ) ^ j = 4 * ∑ j ∈ range m, ((1 / 2 : ℝ) ^ j) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by rw [one_div_pow]; ring
    rw [hinv, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    have hval : 4 * (((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1)) = 8 * (1 - (1 / 2 : ℝ) ^ m) := by ring
    linarith
  by_cases hK : K < 6
  · have hsub : ∑ k ∈ range (K + 1), (k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ k ∈ range 6, (k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    have h6 : ∑ k ∈ range 6, (k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 48 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hsub.trans h6
  · have hsplit : K + 1 = 6 + (K + 1 - 6) := by omega
    rw [hsplit, sum_range_add]
    have hhead : ∑ k ∈ range 6, (k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 40 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have htail : ∑ j ∈ range (K + 1 - 6),
        ((6 + j : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (6 + j) / ((6 + j).factorial : ℝ) ≤ 8 := by
      calc
        ∑ j ∈ range (K + 1 - 6), ((6 + j : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (6 + j) / ((6 + j).factorial : ℝ)
          ≤ ∑ j ∈ range (K + 1 - 6), (4 : ℝ) / (2 : ℝ) ^ j := by
            refine sum_le_sum fun j _ => ?_
            simpa [Nat.add_sub_cancel_left] using weight_tail_bound (6 + j) (by omega)
        _ ≤ 8 := hgeom (K + 1 - 6)
    linarith

/-- Self-contained finite error bound for circular modular-unit-gap-free permutations:
    `|\Pr(A_N) - e^{-2}| ≤ 75 / N` for every `N ≥ 9`. -/
theorem gapFree_prob_approx {N : ℕ} [NeZero N] (hN : 9 ≤ N) :
    |((gapFreeSet N).card : ℝ) / (N.factorial : ℝ) - Real.exp (-2)| ≤ 75 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfacPos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  by_cases hsmall : N < 64
  · have h0 : 0 ≤ ((gapFreeSet N).card : ℝ) / (N.factorial : ℝ) := by positivity
    have h1 : ((gapFreeSet N).card : ℝ) / (N.factorial : ℝ) ≤ 1 := by
      rw [div_le_one hfacPos]
      have hcard : (gapFreeSet N).card ≤ Fintype.card (Equiv.Perm (Fin N)) := card_le_univ _
      rw [Fintype.card_perm, Fintype.card_fin] at hcard
      exact_mod_cast hcard
    have he0 : 0 < Real.exp (-2) := Real.exp_pos (-2)
    have he1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have habs : |((gapFreeSet N).card : ℝ) / (N.factorial : ℝ) - Real.exp (-2)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h75 : (1 : ℝ) ≤ 75 / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have : (N : ℝ) ≤ 64 := by exact_mod_cast hsmall.le
      linarith
    exact habs.trans h75
  · push Not at hsmall
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨hr6, h3K, hNpow⟩ := clog2_bound hsmall
    let r := Nat.clog 2 (n + 1)
    let K := 2 * r
    have hK4 : 4 ≤ K := by omega
    have hKpos : 1 ≤ K := by omega
    have hK_even : Even K := ⟨r, by dsimp [K]; ring⟩
    have hKm1_odd : Odd (K - 1) := ⟨r - 1, by dsimp [K]; omega⟩
    have hgap_eq : gapFreeSet (n + 1) =
        univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ e : Fin (n + 1) × Bool, σ ∉ edgeEvent (n + 1) e := by
      ext σ; simp [gapFreeSet, isGapFree_iff]
    have hup := bonf_upper (edgeEvent (n + 1)) hK_even
    have hlo := bonf_lower (edgeEvent (n + 1)) hKm1_odd
    rw [← hgap_eq] at hup hlo
    rw [show K - 1 + 1 = K by omega] at hlo
    let p : ℝ := ((gapFreeSet (n + 1)).card : ℝ) / ((n + 1).factorial : ℝ)
    let S : ℕ → ℝ := fun k => (bonfSum (edgeEvent (n + 1)) k : ℝ) / ((n + 1).factorial : ℝ)
    let T : ℕ → ℝ := fun k => (2 : ℝ) ^ k / (k.factorial : ℝ)
    have hupP : p ≤ ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k := by
      dsimp only [p, S]
      rw [div_le_iff₀ hfacPos, sum_mul]
      refine hup.trans_eq (sum_congr rfl fun k _ => by field_simp [hfacPos.ne'])
    have hloP : ∑ k ∈ range K, (-1 : ℝ) ^ k * S k ≤ p := by
      dsimp only [p, S]
      rw [le_div_iff₀ hfacPos, sum_mul]
      refine (sum_congr rfl fun k _ => by field_simp [hfacPos.ne']).trans_le hlo
    have hSK_nonneg : 0 ≤ S K := by positivity
    have h2K_le : T K ≤ 1 / (n + 1 : ℝ) := by
      dsimp only [T, K]
      have h8 := pow8_le_even_fac r (by omega)
      have h8r : (8 : ℝ) ^ r ≤ ((2 * r).factorial : ℝ) := by exact_mod_cast h8
      have hpow : (n + 1 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hNpow
      rw [div_le_div_iff₀ (by positivity) hn1pos, one_mul]
      calc
        (2 : ℝ) ^ (2 * r) * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (8 : ℝ) ^ r := by
          rw [← pow_add, show 2 * r + r = 3 * r by ring, pow_mul]; norm_num
        _ ≤ ((2 * r).factorial : ℝ) := h8r
    have hSK_le : S K ≤ 3 / (2 * (n + 1 : ℝ)) := by
      have hu := bonfProb_upper (n := n) (k := K) (by omega) (by omega)
      have hsubK : 0 < (n + 1 : ℝ) - K := by
        have : (K : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (by omega : K < n + 1)
        linarith
      have hrat : (n + 1 : ℝ) / ((n + 1 : ℝ) - K) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ hsubK (by norm_num)]
        have : 3 * (K : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast h3K
        linarith
      calc
        S K ≤ T K * ((n + 1 : ℝ) / ((n + 1 : ℝ) - K)) := hu
        _ ≤ (1 / (n + 1 : ℝ)) * (3 / 2) := mul_le_mul h2K_le hrat (div_nonneg hn1pos.le hsubK.le) (by positivity)
        _ = 3 / (2 * (n + 1 : ℝ)) := by field_simp [hn1pos.ne']
    have hdiff_k : ∀ k ∈ range (K + 1), |S k - T k| ≤
        (3 / (2 * (n + 1 : ℝ))) * ((k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ)) := by
      intro k hk
      have hk_le : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
      by_cases hk0 : k = 0
      · subst hk0
        have hS0 : S 0 = 1 := by
          dsimp only [S]
          rw [bonfSum_zero, Fintype.card_perm, Fintype.card_fin, div_self hfacPos.ne']
        simp [hS0, T]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hu := bonfProb_upper (n := n) (k := k) (by omega) (by omega)
        have hl := bonfProb_lower (n := n) (k := k) (by omega) (by omega)
        have hsub : 0 < (n + 1 : ℝ) - k := by
          have : (k : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (by omega : k < n + 1)
          linarith
        have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith
        have hup_err : S k - T k ≤
            (3 / (2 * (n + 1 : ℝ))) * ((k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ)) := by
          have hrat : (n + 1 : ℝ) / ((n + 1 : ℝ) - k) - 1 ≤ 3 * (k : ℝ) / (2 * (n + 1 : ℝ)) := by
            have heq : (n + 1 : ℝ) / ((n + 1 : ℝ) - k) - 1 = (k : ℝ) / ((n + 1 : ℝ) - k) := by
              field_simp [hsub.ne']; ring
            rw [heq, div_le_div_iff₀ hsub (by positivity)]
            have : 3 * (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 3 * k ≤ n + 1)
            nlinarith
          calc
            S k - T k ≤ T k * ((n + 1 : ℝ) / ((n + 1 : ℝ) - k) - 1) := by linarith
            _ ≤ T k * (3 * (k : ℝ) / (2 * (n + 1 : ℝ))) := mul_le_mul_of_nonneg_left hrat (by positivity)
            _ ≤ T k * (3 * (k : ℝ) ^ 2 / (2 * (n + 1 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply div_le_div_of_nonneg_right _ (by positivity)
              linarith
            _ = (3 / (2 * (n + 1 : ℝ))) * ((k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ)) := by
              dsimp only [T]; ring
        have hlo_err : T k - S k ≤
            (3 / (2 * (n + 1 : ℝ))) * ((k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ)) := by
          have : T k - S k ≤ T k * (3 * (k : ℝ) ^ 2 / (2 * (n + 1 : ℝ))) := by linarith
          exact this.trans_eq (by dsimp only [T]; ring)
        rw [abs_le]
        constructor <;> linarith
    have hsum_err : |∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k -
        ∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ)| ≤ 72 / (n + 1 : ℝ) := by
      have hrew : ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k -
          ∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ) =
          ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (S k - T k) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        dsimp only [T]
        have hneg2 : (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := by
          rw [← mul_pow]; norm_num
        rw [hneg2]; ring
      rw [hrew]
      calc
        |∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (S k - T k)|
          ≤ ∑ k ∈ range (K + 1), |(-1 : ℝ) ^ k * (S k - T k)| := abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ range (K + 1), |S k - T k| := by
            refine sum_congr rfl fun k _ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ k ∈ range (K + 1), (3 / (2 * (n + 1 : ℝ))) * ((k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ)) :=
            sum_le_sum hdiff_k
        _ = (3 / (2 * (n + 1 : ℝ))) * ∑ k ∈ range (K + 1), ((k : ℝ) ^ 2 * (2 : ℝ) ^ k / (k.factorial : ℝ)) := by
            rw [← mul_sum]
        _ ≤ (3 / (2 * (n + 1 : ℝ))) * 48 := mul_le_mul_of_nonneg_left (weight_sum_bound K) (by positivity)
        _ = 72 / (n + 1 : ℝ) := by field_simp [hn1pos.ne']; ring
    have htaylor : |Real.exp (-2) - ∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ)| ≤
        1 / (n + 1 : ℝ) := (exp_neg2_taylor_bound hK4).trans h2K_le
    have hsplit_K : ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k =
        (∑ k ∈ range K, (-1 : ℝ) ^ k * S k) + S K := by
      rw [sum_range_succ]
      have hev : (-1 : ℝ) ^ K = 1 := by
        rcases hK_even with ⟨m, hm⟩; rw [hm, ← two_mul, pow_mul]; norm_num
      rw [hev, one_mul]
    have hp_close : |p - ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k| ≤ S K := by
      rw [abs_le]; constructor <;> linarith
    have htri : |p - Real.exp (-2)| ≤
        |p - ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k| +
        |∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k - ∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ)| +
        |Real.exp (-2) - ∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ)| := by
      have h1 := abs_sub_le p (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k) (Real.exp (-2))
      have h2 := abs_sub_le (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * S k)
        (∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-2))
      rw [abs_sub_comm (∑ k ∈ range (K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-2))] at h2
      linarith
    calc
      |p - Real.exp (-2)|
        ≤ 3 / (2 * (n + 1 : ℝ)) + 72 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := by linarith
      _ ≤ 75 / (n + 1 : ℝ) := by
          have : 3 / (2 * (n + 1 : ℝ)) + 72 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) =
              (149 / 2 : ℝ) / (n + 1 : ℝ) := by field_simp [hn1pos.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by norm_num) hn1pos.le
      _ = 75 / ((n + 1 : ℕ) : ℝ) := by push_cast; rfl

/-- Combined explicit first-order asymptotic bound for orbit rigidity on uniform permutations:
    `|\Pr(R_N) - e^{-2}| ≤ 84 / N` for every odd `N = 2m + 5 ≥ 9`. -/
theorem rigid_prob_approx {m : ℕ} (hm : 2 ≤ m) :
    let N : ℝ := 2 * m + 5
    |((univ.filter fun p : PetalProbability.Cycle m =>
          PetalProbability.gapFree p ∧ ¬PetalProbability.hasExchange p).card : ℝ) /
        (Fintype.card (PetalProbability.Cycle m) : ℝ) - Real.exp (-2)| ≤ 84 / N := by
  intro N
  have hN9 : 9 ≤ 2 * m + 5 := by omega
  have hNpos : (0 : ℝ) < N := by dsimp [N]; positivity
  have hF : (Fintype.card (PetalProbability.Cycle m) : ℝ) = ((2 * m + 5).factorial : ℝ) := by
    simp [PetalProbability.Cycle, PetalProbability.Height, Fintype.card_perm]
  have hpart : (gapFreeSet (2 * m + 5)).card =
      (univ.filter fun p : PetalProbability.Cycle m =>
          PetalProbability.gapFree p ∧ ¬PetalProbability.hasExchange p).card +
      (PetalProbability.loss m).card := by
    have hdisj : Disjoint
        (univ.filter fun p : PetalProbability.Cycle m =>
          PetalProbability.gapFree p ∧ ¬PetalProbability.hasExchange p)
        (PetalProbability.loss m) := by
      unfold PetalProbability.loss
      rw [disjoint_filter]
      intro p _ h1 h2; exact h1.2 h2.2
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext p
    simp only [gapFreeSet, PetalProbability.loss, mem_union, mem_filter, mem_univ, true_and]
    change isGapFree p ↔ (isGapFree p ∧ ¬PetalProbability.hasExchange p) ∨
      (isGapFree p ∧ PetalProbability.hasExchange p)
    by_cases he : PetalProbability.hasExchange p <;> simp [he]
  have hloss := PetalProbability.exchangeLoss hm
  have hloss_le : N * (N + 2) / ((N - 2) * (N - 4) * (N - 6)) ≤ 9 / N := by
    have hNge : (9 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hN9
    have hd : 0 < (N - 2) * (N - 4) * (N - 6) := by
      apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    rw [div_le_div_iff₀ hd hNpos]
    have hdiff : 9 * ((N - 2) * (N - 4) * (N - 6)) - N * (N + 2) * N =
        8 * (N - 9) ^ 3 + 106 * (N - 9) ^ 2 + 360 * (N - 9) + 54 := by ring
    nlinarith [sq_nonneg (N - 9)]
  have hloss_nonneg : 0 ≤ ((PetalProbability.loss m).card : ℝ) /
      (Fintype.card (PetalProbability.Cycle m) : ℝ) := by positivity
  have hgap := gapFree_prob_approx (N := 2 * m + 5) hN9
  have hNcast : ((2 * m + 5 : ℕ) : ℝ) = N := by dsimp [N]; push_cast; ring
  rw [hNcast] at hgap
  have hsplit : ((univ.filter fun p : PetalProbability.Cycle m =>
        PetalProbability.gapFree p ∧ ¬PetalProbability.hasExchange p).card : ℝ) /
      (Fintype.card (PetalProbability.Cycle m) : ℝ) =
      ((gapFreeSet (2 * m + 5)).card : ℝ) / ((2 * m + 5).factorial : ℝ) -
      ((PetalProbability.loss m).card : ℝ) / (Fintype.card (PetalProbability.Cycle m) : ℝ) := by
    rw [hF, hpart, Nat.cast_add, add_div]; ring
  rw [hsplit]
  have htri : |((gapFreeSet (2 * m + 5)).card : ℝ) / ((2 * m + 5).factorial : ℝ) -
        ((PetalProbability.loss m).card : ℝ) / (Fintype.card (PetalProbability.Cycle m) : ℝ) -
        Real.exp (-2)| ≤
      |((gapFreeSet (2 * m + 5)).card : ℝ) / ((2 * m + 5).factorial : ℝ) - Real.exp (-2)| +
      |((PetalProbability.loss m).card : ℝ) / (Fintype.card (PetalProbability.Cycle m) : ℝ)| := by
    have := abs_sub_le (((gapFreeSet (2 * m + 5)).card : ℝ) / ((2 * m + 5).factorial : ℝ) - Real.exp (-2))
      (((PetalProbability.loss m).card : ℝ) / (Fintype.card (PetalProbability.Cycle m) : ℝ)) 0
    have hrew : ((gapFreeSet (2 * m + 5)).card : ℝ) / ((2 * m + 5).factorial : ℝ) -
        ((PetalProbability.loss m).card : ℝ) / (Fintype.card (PetalProbability.Cycle m) : ℝ) -
        Real.exp (-2) =
        (((gapFreeSet (2 * m + 5)).card : ℝ) / ((2 * m + 5).factorial : ℝ) - Real.exp (-2)) -
        ((PetalProbability.loss m).card : ℝ) / (Fintype.card (PetalProbability.Cycle m) : ℝ) := by ring
    rw [hrew]
    exact abs_sub _ _
  rw [abs_of_nonneg hloss_nonneg] at htri
  have hloss' : ((PetalProbability.loss m).card : ℝ) / (Fintype.card (PetalProbability.Cycle m) : ℝ) ≤ 9 / N :=
    hloss.trans hloss_le
  calc
    _ ≤ 75 / N + 9 / N := by linarith
    _ = 84 / N := by ring

end
end CircularGap

#print axioms CircularGap.bonf_upper
#print axioms CircularGap.bonf_lower
#print axioms CircularGap.gapFree_prob_approx
#print axioms CircularGap.rigid_prob_approx
