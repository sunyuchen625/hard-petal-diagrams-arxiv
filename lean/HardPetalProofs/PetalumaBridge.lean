import CircularGap
import HardPetal.OmegaRigidity

namespace PetalumaBridge
open Finset PetalProbability CircularGap HardPetal HardPetal.Omega
open scoped Classical
noncomputable section

/-- Represent a permutation `p : Equiv.Perm (Fin (2*m+5))` as a `HardPetal.Word`. -/
def toWord {m : ℕ} (p : Cycle m) : Word :=
  (List.finRange (2 * m + 5)).map fun i => (p i).val

theorem toWord_length {m : ℕ} (p : Cycle m) : (toWord p).length = 2 * m + 5 := by
  simp [toWord]

theorem toWord_getElem {m : ℕ} (p : Cycle m) {i : ℕ} (hi : i < 2 * m + 5) :
    (toWord p)[i]'(by rw [toWord_length]; exact hi) = (p ⟨i, hi⟩).val := by
  simp [toWord]

theorem toWord_getElem! {m : ℕ} (p : Cycle m) {i : ℕ} (hi : i < 2 * m + 5) :
    (toWord p)[i]! = (p ⟨i, hi⟩).val := by
  rw [getElem!_pos _ _ (by rw [toWord_length]; exact hi), toWord_getElem]

theorem toWord_isPetalWord {m : ℕ} (p : Cycle m) : IsPetalWord (toWord p) := by
  refine ⟨by rw [toWord_length]; omega, by rw [toWord_length]; omega, ?_⟩
  rw [toWord_length]
  have h1 : ((List.finRange (2 * m + 5)).map p).Perm (List.finRange (2 * m + 5)) := by
    rw [List.perm_iff_count]
    intro a
    conv_lhs => rw [← p.apply_symm_apply a]
    rw [List.count_map_of_injective _ _ p.injective]
    simp [List.nodup_finRange, List.count_eq_one_of_mem]
  have h2 := h1.map Fin.val
  have h3 : (List.finRange (2 * m + 5)).map Fin.val = List.range (2 * m + 5) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  have hperm : (toWord p).Perm (List.range (2 * m + 5)) := by
    simpa only [toWord, List.map_map, Function.comp_def, h3] using h2
  intro x hx
  rw [hperm.count_eq]
  exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hx)

/-! ### Dihedral group actions on `Cycle m` matching `orbitWord` -/

/-- Reverse index or height `x ↦ (2*m+4) - x` as a permutation of `Height m`. -/
def revEquiv (m : ℕ) : Equiv.Perm (Height m) where
  toFun x := ⟨2 * m + 4 - x.val, by omega⟩
  invFun x := ⟨2 * m + 4 - x.val, by omega⟩
  left_inv x := by apply Fin.ext; dsimp; omega
  right_inv x := by apply Fin.ext; dsimp; omega

theorem revEquiv_val {m : ℕ} (x : Height m) : (revEquiv m x).val = 2 * m + 4 - x.val := rfl

private theorem revEquiv_invol {m : ℕ} (x : Height m) : revEquiv m (revEquiv m x) = x := by
  apply Fin.ext; dsimp [revEquiv]; omega

private theorem revEquiv_eq_neg_sub_one {m : ℕ} (x : Height m) :
    revEquiv m x = -x - 1 := by
  have hsum : revEquiv m x + (x + 1) = 0 := by
    apply Fin.ext
    rw [Fin.val_add, revEquiv_val, Fin.val_add_one]
    by_cases hx : x = Fin.last (2 * m + 4)
    · subst hx; simp
    · have hlt : x.val < 2 * m + 4 := Fin.val_lt_last hx
      simp [hx]
      have : 2 * m + 4 - x.val + (x.val + 1) = 2 * m + 5 := by omega
      rw [this, Nat.mod_self]
  have := eq_neg_of_add_eq_zero_left hsum
  rw [this]; abel

def orbitPerm {m : ℕ} (p : Cycle m) (r s : ℕ) (rev : Bool) : Cycle m :=
  let shifted : Cycle m := p.trans (Equiv.addRight (Fin.ofNat (2 * m + 5) r))
  let body : Cycle m := if rev then ((revEquiv m).trans shifted).trans (revEquiv m) else shifted
  (Equiv.addLeft (Fin.ofNat (2 * m + 5) s)).trans body

private theorem spin_eq_add_val {m r : ℕ} (hr : r < 2 * m + 5) (x : Height m) :
    spin (2 * m + 5) r x.val = (x + Fin.ofNat (2 * m + 5) r).val := by
  unfold spin
  have hrval : (Fin.ofNat (2 * m + 5) r).val = r := by
    change r % (2 * m + 5) = r; exact Nat.mod_eq_of_lt hr
  rw [Fin.val_add, hrval]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem orbitWord_toWord {m : ℕ} (p : Cycle m) {r : ℕ} (hr : r < 2 * m + 5) (s : ℕ) (rev : Bool) :
    orbitWord (toWord p) r s rev = toWord (orbitPerm p r s rev) := by
  apply List.ext_getElem
  · rw [orbitWord_length, toWord_length, toWord_length]
  intro i hi1 hi2
  have hi : i < 2 * m + 5 := by rwa [toWord_length] at hi2
  rw [toWord_getElem _ hi]
  have hlen : (toWord p).length = 2 * m + 5 := toWord_length p
  have hs_val : (Fin.ofNat (2 * m + 5) s).val = s % (2 * m + 5) := rfl
  have hidx : ((Fin.ofNat (2 * m + 5) s) + ⟨i, hi⟩).val = (i + s) % (2 * m + 5) := by
    rw [Fin.val_add, hs_val]; simp [Nat.add_comm, Nat.add_mod]
  cases rev
  · simp only [orbitWord, hlen, Bool.false_eq_true, ↓reduceIte, orbitPerm, Equiv.trans_apply,
      Equiv.coe_addLeft, Equiv.coe_addRight]
    rw [rotPos_getElem (by simp [hlen])]
    simp only [List.length_map, List.getElem_map, hlen]
    rw [toWord_getElem p (Nat.mod_lt _ (by omega))]
    have hfin : (⟨(i + s) % (2 * m + 5), Nat.mod_lt _ (by omega)⟩ : Height m) =
        Fin.ofNat (2 * m + 5) s + ⟨i, hi⟩ := Fin.ext hidx.symm
    rw [hfin]
    exact spin_eq_add_val hr _
  · simp only [orbitWord, hlen, ↓reduceIte, orbitPerm, Equiv.trans_apply,
      Equiv.coe_addLeft, Equiv.coe_addRight, revEquiv_val]
    rw [rotPos_getElem (by simp [symWord, hlen])]
    simp only [symWord, List.length_map, List.length_reverse,
      List.getElem_map, List.getElem_reverse, hlen]
    rw [toWord_getElem p (by omega)]
    have hrev_idx : (⟨2 * m + 5 - 1 - (i + s) % (2 * m + 5), by omega⟩ : Height m) =
        revEquiv m (Fin.ofNat (2 * m + 5) s + ⟨i, hi⟩) := by
      apply Fin.ext; rw [revEquiv_val, hidx]; dsimp
    rw [hrev_idx]
    have hsp := spin_eq_add_val hr (p (revEquiv m (Fin.ofNat (2 * m + 5) s + ⟨i, hi⟩)))
    rw [hsp]; omega

/-! ### Bridging `TMinusAtHead`, `XMoveAtZero`, `gapFree`, and `hasExchange` -/

private theorem pairsAdj_iff (L : List ℕ) (e : ℕ × ℕ) :
    e ∈ pairsAdj L ↔ ∃ i, 2 * i + 1 < L.length ∧ e = (L[2 * i]!, L[2 * i + 1]!) := by
  match L with
  | [] | [_] => simp [pairsAdj]
  | a :: b :: rest =>
    rw [pairsAdj, List.mem_cons, pairsAdj_iff rest]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i + 1, by simp; omega, by
          have h1 : (a :: b :: rest)[2 * (i + 1)]! = rest[2 * i]! := by
            rw [show 2 * (i + 1) = (2 * i) + 2 by omega]; rfl
          have h2 : (a :: b :: rest)[2 * (i + 1) + 1]! = rest[2 * i + 1]! := by
            rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]; rfl
          rw [h1, h2]⟩
    · rintro ⟨i, hi, he⟩
      cases i with
      | zero => exact Or.inl he
      | succ i =>
        right
        refine ⟨i, by simp at hi; omega, ?_⟩
        have h1 : (a :: b :: rest)[2 * (i + 1)]! = rest[2 * i]! := by
          rw [show 2 * (i + 1) = (2 * i) + 2 by omega]; rfl
        have h2 : (a :: b :: rest)[2 * (i + 1) + 1]! = rest[2 * i + 1]! := by
          rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]; rfl
        rw [h1, h2] at he
        exact he

private theorem pairsAtZero_toWord {m : ℕ} (q : Cycle m) (e : ℕ × ℕ) :
    e ∈ pairsAtZero (toWord q) ↔
      ∃ i : Fin (m + 2), e = (entry q 0 0 i false, entry q 0 0 i true) := by
  have hcons : toWord q = (q 0).val :: (toWord q).tail := by
    have hlen : 0 < (toWord q).length := by rw [toWord_length]; omega
    cases hw : toWord q with
    | nil => simp [hw] at hlen
    | cons a rest =>
      have ha : a = (q 0).val := by
        have := toWord_getElem q (i := 0) (by omega)
        simpa [hw] using this
      simp [ha]
  rw [hcons, pairsAtZero, pairsAdj_iff]
  have htail_len : (toWord q).tail.length = 2 * m + 4 := by
    rw [List.length_tail, toWord_length]; omega
  have htail_get : ∀ k (hk : k < 2 * m + 4), (toWord q).tail[k]! = (q ⟨k + 1, by omega⟩).val := by
    intro k hk
    have h1 : (toWord q)[k + 1]! = (toWord q).tail[k]! := by
      rw [hcons]; rfl
    rw [← h1, toWord_getElem! q (by omega)]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [htail_len] at hi
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [htail_get (2 * i) (by omega), htail_get (2 * i + 1) (by omega)]
    simp only [entry, positions_pair, zero_add, sub_zero, Bool.toNat_false, Bool.toNat_true]
    exact Prod.ext
      (congrArg Fin.val (congrArg q (Fin.ext (by dsimp))))
      (congrArg Fin.val (congrArg q (Fin.ext (by dsimp; omega))))
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, by rw [htail_len]; omega, ?_⟩
    rw [htail_get (2 * i.val) (by omega), htail_get (2 * i.val + 1) (by omega)]
    simp only [entry, positions_pair, zero_add, sub_zero, Bool.toNat_false, Bool.toNat_true]
    exact Prod.ext
      (congrArg Fin.val (congrArg q (Fin.ext (by dsimp))))
      (congrArg Fin.val (congrArg q (Fin.ext (by dsimp; omega))))

private theorem tMinusAtHead_toWord {m : ℕ} (q : Cycle m) :
    (∃ z, TMinusAtHead (toWord q) z) ↔
      (q 0).val + 1 = (q 1).val ∨ (q 1).val + 1 = (q 0).val := by
  have hlen : 2 ≤ (toWord q).length := by rw [toWord_length]; omega
  have hq0 : (toWord q)[0]! = (q 0).val := toWord_getElem! q (by omega)
  have hq1 : (toWord q)[1]! = (q 1).val := toWord_getElem! q (by omega)
  constructor
  · rintro ⟨_, a, b, rest, heq, hab, _⟩
    have ha : a = (q 0).val := by rw [← hq0, heq]; rfl
    have hb : b = (q 1).val := by rw [← hq1, heq]; rfl
    rwa [ha, hb] at hab
  · intro hab
    cases hw : toWord q with
    | nil => simp [hw] at hlen
    | cons a rest =>
      cases rest with
      | nil => simp [hw] at hlen
      | cons b tail =>
        have ha : a = (q 0).val := by rw [← hq0, hw]; rfl
        have hb : b = (q 1).val := by rw [← hq1, hw]; rfl
        exact ⟨tail.map (fun x => if x < min a b then x else x - 2), a, b, tail, rfl,
          by rwa [ha, hb], rfl⟩

private theorem xMoveAtZero_iff_exchangeAt {m : ℕ} (q : Cycle m) :
    (∃ z, XMoveAtZero (toWord q) z) ↔ ∃ u w, ExchangeAt q 0 0 u w := by
  constructor
  · rintro ⟨_, _, _, u, w, huw, htop, ⟨e1, he1, hsp1⟩, ⟨e2, he2, hsp2⟩, hall, _⟩
    rw [toWord_length] at htop
    obtain ⟨i1, rfl⟩ := (pairsAtZero_toWord q e1).mp he1
    obtain ⟨i2, rfl⟩ := (pairsAtZero_toWord q e2).mp he2
    refine ⟨u, w, huw, htop, ?_, ?_, ?_⟩
    · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp1
      rcases hsp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i1, false, h1, h2⟩
      · exact ⟨i1, true, h2, h1⟩
    · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp2
      rcases hsp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i2, false, h1, h2⟩
      · exact ⟨i2, true, h2, h1⟩
    · intro i
      have hv := hall _ ((pairsAtZero_toWord q _).mpr ⟨i, rfl⟩)
      simp only [validOtherPair, samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hv
      simp only [mem_Ico]
      rcases hv with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | hiff)
      · constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
      · by_cases hF : u + 2 ≤ entry q 0 0 i false ∧ entry q 0 0 i false ≤ w - 1 <;>
          by_cases hT : u + 2 ≤ entry q 0 0 i true ∧ entry q 0 0 i true ≤ w - 1 <;>
          simp_all <;> constructor <;> intro h <;> omega
  · rintro ⟨u, w, h⟩
    refine ⟨(toWord q).map (swapMW u w), by rw [toWord_length]; omega, by rw [toWord_length]; omega,
      u, w, h.gap, by rw [toWord_length]; exact h.top, ?_, ?_, ?_, rfl⟩
    · obtain ⟨i, d, h1, h2⟩ := h.outer
      refine ⟨(entry q 0 0 i false, entry q 0 0 i true), (pairsAtZero_toWord q _).mpr ⟨i, rfl⟩, ?_⟩
      cases d <;> simp only [Bool.not_false, Bool.not_true] at h2 <;> simp [samePair, h1, h2]
    · obtain ⟨i, d, h1, h2⟩ := h.inner
      refine ⟨(entry q 0 0 i false, entry q 0 0 i true), (pairsAtZero_toWord q _).mpr ⟨i, rfl⟩, ?_⟩
      cases d <;> simp only [Bool.not_false, Bool.not_true] at h2 <;> simp [samePair, h1, h2]
    · intro e he
      obtain ⟨i, rfl⟩ := (pairsAtZero_toWord q e).mp he
      have hc := h.closed i
      simp only [mem_Ico] at hc
      have hgap := h.gap
      simp only [validOtherPair, Bool.or_eq_true, beq_iff_eq]
      right
      by_cases hF : u + 2 ≤ entry q 0 0 i false ∧ entry q 0 0 i false ≤ w - 1
      · have hT : u + 2 ≤ entry q 0 0 i true ∧ entry q 0 0 i true ≤ w - 1 := by
          have := hc.mp ⟨hF.1, by omega⟩; exact ⟨this.1, by omega⟩
        simp [hF, hT]
      · have hT : ¬(u + 2 ≤ entry q 0 0 i true ∧ entry q 0 0 i true ≤ w - 1) := by
          intro ht; apply hF
          have := hc.mpr ⟨ht.1, by omega⟩; exact ⟨this.1, by omega⟩
        simp [hF, hT]

/-! ### Dihedral invariance of `gapFree` and `hasExchange` -/

private theorem gapFree_shift_pos {m : ℕ} (p : Cycle m) (s : Height m) :
    gapFree ((Equiv.addLeft s).trans p) ↔ gapFree p := by
  constructor
  · intro h i
    have hi := h (i - s)
    simp only [Equiv.trans_apply, Equiv.coe_addLeft] at hi
    have h1 : s + (i - s) = i := by abel
    have h2 : s + (i - s + 1) = i + 1 := by abel
    rwa [h1, h2] at hi
  · intro h i
    simp only [Equiv.trans_apply, Equiv.coe_addLeft]
    rw [← add_assoc]
    exact h (s + i)

private theorem gapFree_shift_height {m : ℕ} (p : Cycle m) (r : Height m) :
    gapFree (p.trans (Equiv.addRight r)) ↔ gapFree p := by
  constructor
  · intro h i
    have hi := h i
    simp only [Equiv.trans_apply, Equiv.coe_addRight] at hi
    constructor
    · intro heq; apply hi.1; rw [heq]; abel
    · intro heq; apply hi.2; rw [heq]; abel
  · intro h i
    simp only [Equiv.trans_apply, Equiv.coe_addRight]
    constructor
    · intro heq; apply (h i).1
      have := congrArg (· - r) heq
      simpa [add_sub_cancel_right, add_assoc, add_comm, add_left_comm] using this
    · intro heq; apply (h i).2
      have := congrArg (· - r) heq
      simpa [add_sub_cancel_right, add_assoc, add_comm, add_left_comm] using this

private theorem gapFree_rev {m : ℕ} (p : Cycle m) :
    gapFree (((revEquiv m).trans p).trans (revEquiv m)) ↔ gapFree p := by
  have hrev_add : ∀ x : Height m, revEquiv m (x + 1) = revEquiv m x - 1 := by
    intro x; rw [revEquiv_eq_neg_sub_one, revEquiv_eq_neg_sub_one]; abel
  have hrev_sub : ∀ x : Height m, revEquiv m (x - 1) = revEquiv m x + 1 := by
    intro x; rw [revEquiv_eq_neg_sub_one, revEquiv_eq_neg_sub_one]; abel
  constructor
  · intro h i
    have hi := h (revEquiv m (i + 1))
    simp only [Equiv.trans_apply] at hi
    have hstep : revEquiv m (i + 1) + 1 = revEquiv m i := by
      rw [hrev_add]; abel
    rw [hstep, revEquiv_invol, revEquiv_invol] at hi
    constructor
    · intro heq; apply hi.1; rw [heq, hrev_add]; abel
    · intro heq; apply hi.2; rw [heq, hrev_add]; abel
  · intro h i
    simp only [Equiv.trans_apply]
    have hstep : revEquiv m (i + 1) + 1 = revEquiv m i := by
      rw [hrev_add]; abel
    have hi := h (revEquiv m (i + 1))
    rw [hstep] at hi
    constructor
    · intro heq; apply hi.1
      have := congrArg (revEquiv m) heq
      rw [revEquiv_invol] at this
      rw [hrev_add (revEquiv m (p (revEquiv m i))), revEquiv_invol] at this
      exact eq_add_of_sub_eq this.symm
    · intro heq; apply hi.2
      have := congrArg (revEquiv m) heq
      rw [revEquiv_invol] at this
      rw [hrev_add (revEquiv m (p (revEquiv m (i + 1)))), revEquiv_invol] at this
      exact eq_add_of_sub_eq this.symm

theorem gapFree_orbitPerm {m : ℕ} (p : Cycle m) (r s : ℕ) (rev : Bool) :
    gapFree (orbitPerm p r s rev) ↔ gapFree p := by
  unfold orbitPerm
  rw [gapFree_shift_pos]
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, gapFree_shift_height]
  · simp only [↓reduceIte, gapFree_rev, gapFree_shift_height]

private theorem entry_shift {m : ℕ} (p : Cycle m) (s r b x : Height m) (i : Fin (m + 2)) (d : Bool) :
    entry ((Equiv.addLeft s).trans (p.trans (Equiv.addRight r))) b x i d =
      entry p (s + b) (x - r) i d := by
  simp only [entry, Equiv.trans_apply, Equiv.coe_addLeft, Equiv.coe_addRight, positions_pair]
  have hd : d.toNat ≤ 1 := by cases d <;> decide
  congr 1
  have h1 : s + (b + ⟨d.toNat + 2 * i.val + 1, by omega⟩) =
      s + b + ⟨d.toNat + 2 * i.val + 1, by omega⟩ := by abel
  rw [h1]; abel

private theorem entry_rev {m : ℕ} (p : Cycle m) (b x : Height m) (i : Fin (m + 2)) (d : Bool) :
    let q : Cycle m := ((revEquiv m).trans p).trans (revEquiv m)
    let j : Fin (m + 2) := ⟨m + 1 - i.val, by omega⟩
    entry q (revEquiv m b) (-x) j (!d) = 2 * m + 4 - entry p b x i d := by
  intro q j
  have hpos : positions (revEquiv m b) (some (j, !d)) = revEquiv m (positions b (some (i, d))) := by
    rw [positions_pair, positions_pair, revEquiv_eq_neg_sub_one, revEquiv_eq_neg_sub_one]
    have hd : d.toNat ≤ 1 := by cases d <;> decide
    have hnd : (!d).toNat ≤ 1 := by cases d <;> decide
    have hsum : (⟨(!d).toNat + 2 * j.val + 1, by omega⟩ : Height m) +
        (⟨d.toNat + 2 * i.val + 1, by omega⟩ : Height m) = 0 := by
      apply Fin.ext
      rw [Fin.val_add]
      have htot : (!d).toNat + 2 * j.val + 1 + (d.toNat + 2 * i.val + 1) = 2 * m + 5 := by
        dsimp [j]; cases d <;> simp <;> omega
      rw [htot, Nat.mod_self]; rfl
    have hneg : (⟨(!d).toNat + 2 * j.val + 1, by omega⟩ : Height m) =
        -(⟨d.toNat + 2 * i.val + 1, by omega⟩ : Height m) := eq_neg_of_add_eq_zero_left hsum
    rw [hneg]; abel
  dsimp only [entry, q]
  rw [hpos]
  simp only [Equiv.trans_apply, revEquiv_invol]
  set y := p (positions b (some (i, d)))
  have hrev_eq : revEquiv m y - (-x) = revEquiv m (y - x) := by
    rw [revEquiv_eq_neg_sub_one, revEquiv_eq_neg_sub_one]; abel
  rw [hrev_eq, revEquiv_val]

private theorem hasExchange_rev_imp {m : ℕ} (p : Cycle m) :
    hasExchange p → hasExchange (((revEquiv m).trans p).trans (revEquiv m)) := by
  rintro ⟨b, x, u, w, h⟩
  let q : Cycle m := ((revEquiv m).trans p).trans (revEquiv m)
  refine ⟨revEquiv m b, -x, 2 * m + 3 - w, 2 * m + 3 - u, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.gap; have := h.top; omega
  · have := h.gap; have := h.top; omega
  · obtain ⟨i, d, h1, h2⟩ := h.outer
    let j : Fin (m + 2) := ⟨m + 1 - i.val, by omega⟩
    have e1 := entry_rev p b x i d
    have e2 := entry_rev p b x i (!d)
    rw [Bool.not_not] at e2
    refine ⟨j, d, ?_, ?_⟩
    · change entry q (revEquiv m b) (-x) j d = _; rw [e2, h2]; have := h.gap; have := h.top; omega
    · change entry q (revEquiv m b) (-x) j (!d) = _; rw [e1, h1]; have := h.gap; have := h.top; omega
  · obtain ⟨i, d, h1, h2⟩ := h.inner
    let j : Fin (m + 2) := ⟨m + 1 - i.val, by omega⟩
    have e1 := entry_rev p b x i d
    have e2 := entry_rev p b x i (!d)
    rw [Bool.not_not] at e2
    refine ⟨j, d, ?_, ?_⟩
    · change entry q (revEquiv m b) (-x) j d = _; rw [e2, h2]; have := h.gap; have := h.top; omega
    · change entry q (revEquiv m b) (-x) j (!d) = _; rw [e1, h1]; have := h.gap; have := h.top; omega
  · intro j
    let i : Fin (m + 2) := ⟨m + 1 - j.val, by omega⟩
    have hj_eq : (⟨m + 1 - i.val, by omega⟩ : Fin (m + 2)) = j := by
      apply Fin.ext; dsimp [i]; omega
    have eF : entry (((revEquiv m).trans p).trans (revEquiv m)) (revEquiv m b) (-x) j false =
        2 * m + 4 - entry p b x i true := by
      have := entry_rev p b x i true
      simpa [hj_eq] using this
    have eT : entry (((revEquiv m).trans p).trans (revEquiv m)) (revEquiv m b) (-x) j true =
        2 * m + 4 - entry p b x i false := by
      have := entry_rev p b x i false
      simpa [hj_eq] using this
    have hc := h.closed i
    have hltF : entry p b x i false < 2 * m + 5 := (p (positions b (some (i, false))) - x).isLt
    have hltT : entry p b x i true < 2 * m + 5 := (p (positions b (some (i, true))) - x).isLt
    have hgap := h.gap
    have htop := h.top
    rw [eF, eT]
    simp only [mem_Ico] at hc ⊢
    constructor <;> intro hmem
    · have := hc.mpr ⟨by omega, by omega⟩; omega
    · have := hc.mp ⟨by omega, by omega⟩; omega

private theorem hasExchange_rev {m : ℕ} (p : Cycle m) :
    hasExchange (((revEquiv m).trans p).trans (revEquiv m)) ↔ hasExchange p := by
  constructor
  · intro h
    have h2 := hasExchange_rev_imp _ h
    have heq : (((revEquiv m).trans (((revEquiv m).trans p).trans (revEquiv m))).trans (revEquiv m)) = p := by
      ext x; simp [Equiv.trans_apply, revEquiv_invol]
    rwa [heq] at h2
  · exact hasExchange_rev_imp p

private theorem hasExchange_shift {m : ℕ} (p : Cycle m) (s r : Height m) :
    hasExchange ((Equiv.addLeft s).trans (p.trans (Equiv.addRight r))) ↔ hasExchange p := by
  constructor
  · rintro ⟨b, x, u, w, h⟩
    refine ⟨s + b, x - r, u, w, h.gap, h.top, ?_, ?_, ?_⟩
    · obtain ⟨i, d, h1, h2⟩ := h.outer
      exact ⟨i, d, by rwa [entry_shift] at h1, by rwa [entry_shift] at h2⟩
    · obtain ⟨i, d, h1, h2⟩ := h.inner
      exact ⟨i, d, by rwa [entry_shift] at h1, by rwa [entry_shift] at h2⟩
    · intro i
      simpa only [entry_shift] using h.closed i
  · rintro ⟨b, x, u, w, h⟩
    refine ⟨b - s, x + r, u, w, h.gap, h.top, ?_, ?_, ?_⟩
    · obtain ⟨i, d, h1, h2⟩ := h.outer
      refine ⟨i, d, ?_, ?_⟩
      · rw [entry_shift]; simpa [show s + (b - s) = b by abel, show x + r - r = x by abel] using h1
      · rw [entry_shift]; simpa [show s + (b - s) = b by abel, show x + r - r = x by abel] using h2
    · obtain ⟨i, d, h1, h2⟩ := h.inner
      refine ⟨i, d, ?_, ?_⟩
      · rw [entry_shift]; simpa [show s + (b - s) = b by abel, show x + r - r = x by abel] using h1
      · rw [entry_shift]; simpa [show s + (b - s) = b by abel, show x + r - r = x by abel] using h2
    · intro i
      rw [entry_shift, entry_shift]
      simpa [show s + (b - s) = b by abel, show x + r - r = x by abel] using h.closed i

theorem hasExchange_orbitPerm {m : ℕ} (p : Cycle m) (r s : ℕ) (rev : Bool) :
    hasExchange (orbitPerm p r s rev) ↔ hasExchange p := by
  unfold orbitPerm
  have h0 : ∀ q : Cycle m, hasExchange ((Equiv.addLeft (Fin.ofNat (2 * m + 5) s)).trans q) ↔ hasExchange q := by
    intro q
    have := hasExchange_shift q (Fin.ofNat (2 * m + 5) s) 0
    have hq : q.trans (Equiv.addRight (0 : Height m)) = q := by ext x; simp
    rwa [hq] at this
  rw [h0]
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := hasExchange_shift p 0 (Fin.ofNat (2 * m + 5) r)
    have hp : (Equiv.addLeft (0 : Height m)).trans (p.trans (Equiv.addRight (Fin.ofNat (2 * m + 5) r))) =
        p.trans (Equiv.addRight (Fin.ofNat (2 * m + 5) r)) := by ext x; simp
    rwa [hp] at this
  · simp only [↓reduceIte, hasExchange_rev]
    have := hasExchange_shift p 0 (Fin.ofNat (2 * m + 5) r)
    have hp : (Equiv.addLeft (0 : Height m)).trans (p.trans (Equiv.addRight (Fin.ofNat (2 * m + 5) r))) =
        p.trans (Equiv.addRight (Fin.ofNat (2 * m + 5) r)) := by ext x; simp
    rwa [hp] at this

/-! ### Exact equivalence with `HardPetal.Omega.Rigid` -/

theorem gapFree_iff_noOrbitTMinus {m : ℕ} (p : Cycle m) :
    gapFree p ↔ ∀ q, InDihedralOrbit (toWord p) q → ∀ z, ¬TMinusAtHead q z := by
  constructor
  · rintro hg _ ⟨r, s, rev, hr, rfl⟩ z hz
    rw [toWord_length] at hr
    rw [orbitWord_toWord p hr s rev] at hz
    have hunit := (tMinusAtHead_toWord (orbitPerm p r s rev)).mp ⟨z, hz⟩
    have hg' := (gapFree_orbitPerm p r s rev).mpr hg 0
    rw [zero_add] at hg'
    rcases hunit with h1 | h1
    · apply hg'.1
      apply Fin.ext
      rw [Fin.val_add_one]
      have hne : orbitPerm p r s rev 0 ≠ Fin.last (2 * m + 4) := by
        intro e; rw [e, Fin.val_last] at h1; omega
      simp [hne, h1]
    · apply hg'.2
      apply Fin.ext
      rw [Fin.val_add_one]
      have hne : orbitPerm p r s rev 1 ≠ Fin.last (2 * m + 4) := by
        intro e; rw [e, Fin.val_last] at h1; omega
      simp [hne, h1]
  · intro h i
    let r : ℕ := (-(p i)).val
    have hr : r < 2 * m + 5 := (-(p i)).isLt
    let q := orbitPerm p r i.val false
    have horb : InDihedralOrbit (toWord p) (toWord q) := by
      refine ⟨r, i.val, false, by rw [toWord_length]; exact hr, ?_⟩
      exact orbitWord_toWord p hr i.val false
    have hnot : ¬∃ z, TMinusAtHead (toWord q) z := fun ⟨z, hz⟩ => h (toWord q) horb z hz
    rw [tMinusAtHead_toWord] at hnot
    have hq0 : q 0 = 0 := by
      simp only [q, orbitPerm, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
        Equiv.coe_addLeft, Equiv.coe_addRight, add_zero]
      have hfi : Fin.ofNat (2 * m + 5) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hfr : Fin.ofNat (2 * m + 5) r = -(p i) := Fin.ext (Nat.mod_eq_of_lt hr)
      rw [hfi, hfr]; abel
    have hq1 : q 1 = p (i + 1) - p i := by
      simp only [q, orbitPerm, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
        Equiv.coe_addLeft, Equiv.coe_addRight]
      have hfi : Fin.ofNat (2 * m + 5) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hfr : Fin.ofNat (2 * m + 5) r = -(p i) := Fin.ext (Nat.mod_eq_of_lt hr)
      rw [hfi, hfr]; abel
    constructor
    · intro heq
      apply hnot; left
      rw [hq0, hq1, heq, add_sub_cancel_left]
      simp
    · intro heq
      -- Also test with r' = -(p (i+1))
      let r' : ℕ := (-(p (i + 1))).val
      have hr' : r' < 2 * m + 5 := (-(p (i + 1))).isLt
      let q' := orbitPerm p r' i.val false
      have horb' : InDihedralOrbit (toWord p) (toWord q') :=
        ⟨r', i.val, false, by rw [toWord_length]; exact hr', orbitWord_toWord p hr' i.val false⟩
      have hnot' : ¬∃ z, TMinusAtHead (toWord q') z := fun ⟨z, hz⟩ => h (toWord q') horb' z hz
      rw [tMinusAtHead_toWord] at hnot'
      have hq'0 : q' 0 = p i - p (i + 1) := by
        simp only [q', orbitPerm, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
          Equiv.coe_addLeft, Equiv.coe_addRight, add_zero]
        have hfi : Fin.ofNat (2 * m + 5) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        have hfr' : Fin.ofNat (2 * m + 5) r' = -(p (i + 1)) := Fin.ext (Nat.mod_eq_of_lt hr')
        rw [hfi, hfr']; abel
      have hq'1 : q' 1 = 0 := by
        simp only [q', orbitPerm, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
          Equiv.coe_addLeft, Equiv.coe_addRight]
        have hfi : Fin.ofNat (2 * m + 5) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        have hfr' : Fin.ofNat (2 * m + 5) r' = -(p (i + 1)) := Fin.ext (Nat.mod_eq_of_lt hr')
        rw [hfi, hfr']; abel
      apply hnot'; right
      rw [hq'0, hq'1, heq, add_sub_cancel_left]
      simp

theorem hasExchange_iff_orbitXMove {m : ℕ} (p : Cycle m) :
    hasExchange p ↔ ∃ q, InDihedralOrbit (toWord p) q ∧ ∃ z, XMoveAtZero q z := by
  constructor
  · rintro ⟨b, x, u, w, h⟩
    let r : ℕ := (-x).val
    have hr : r < 2 * m + 5 := (-x).isLt
    let q := orbitPerm p r b.val false
    have horb : InDihedralOrbit (toWord p) (toWord q) :=
      ⟨r, b.val, false, by rw [toWord_length]; exact hr, orbitWord_toWord p hr b.val false⟩
    refine ⟨toWord q, horb, (xMoveAtZero_iff_exchangeAt q).mpr ⟨u, w, ?_⟩⟩
    have hq_eq : q = (Equiv.addLeft b).trans (p.trans (Equiv.addRight (-x))) := by
      unfold q orbitPerm
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfb : Fin.ofNat (2 * m + 5) b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      have hfr : Fin.ofNat (2 * m + 5) r = -x := Fin.ext (Nat.mod_eq_of_lt hr)
      rw [hfb, hfr]
    have hent : ∀ i d, entry q 0 0 i d = entry p b x i d := by
      intro i d
      rw [hq_eq, entry_shift]
      simp [show b + 0 = b by abel, show (0 : Height m) - (-x) = x by abel]
    refine ⟨h.gap, h.top, ?_, ?_, ?_⟩
    · obtain ⟨i, d, h1, h2⟩ := h.outer
      exact ⟨i, d, by rw [hent]; exact h1, by rw [hent]; exact h2⟩
    · obtain ⟨i, d, h1, h2⟩ := h.inner
      exact ⟨i, d, by rw [hent]; exact h1, by rw [hent]; exact h2⟩
    · intro i; simp only [hent]; exact h.closed i
  · rintro ⟨_, ⟨r, s, rev, hr, rfl⟩, z, hz⟩
    rw [toWord_length] at hr
    rw [orbitWord_toWord p hr s rev] at hz
    obtain ⟨u, w, hex⟩ := (xMoveAtZero_iff_exchangeAt (orbitPerm p r s rev)).mp ⟨z, hz⟩
    exact (hasExchange_orbitPerm p r s rev).mp ⟨0, 0, u, w, hex⟩

/-- Exact equivalence between `PetalProbability` conditions and `HardPetal.Omega.Rigid`. -/
theorem rigid_iff {m : ℕ} (p : Cycle m) :
    Rigid (toWord p) ↔ gapFree p ∧ ¬hasExchange p := by
  rw [gapFree_iff_noOrbitTMinus, hasExchange_iff_orbitXMove]
  unfold Rigid
  constructor
  · intro h
    refine ⟨fun q hq z => (h q hq z).1, ?_⟩
    rintro ⟨q, hq, z, hz⟩
    exact (h q hq z).2 hz
  · rintro ⟨h1, h2⟩ q hq z
    exact ⟨h1 q hq z, fun hx => h2 ⟨q, hq, z, hx⟩⟩

/-! ### Exact `N`-to-`1` cyclic-word quotient (`CyclicCycle m`) -/

/-- Canonical cyclic words of odd length `2*m+5`, represented by the unique cyclic shift starting at `0`. -/
abbrev CyclicCycle (m : ℕ) := {p : Cycle m // p 0 = 0}

def cycleEquiv (m : ℕ) : Cycle m ≃ Height m × CyclicCycle m where
  toFun p := (p.symm 0, ⟨(Equiv.addLeft (p.symm 0)).trans p, by simp⟩)
  invFun x := (Equiv.addLeft (-x.1)).trans x.2.val
  left_inv p := by
    ext i; simp only [Equiv.trans_apply, Equiv.coe_addLeft, add_neg_cancel_left]
  right_inv := by
    rintro ⟨k, ⟨q, hq⟩⟩
    apply Prod.ext
    · have h0 : ((Equiv.addLeft (-k)).trans q) k = 0 := by
        simp only [Equiv.trans_apply, Equiv.coe_addLeft, neg_add_cancel, hq]
      have := congrArg ((Equiv.addLeft (-k)).trans q).symm h0
      simpa using this.symm
    · apply Subtype.ext; ext i
      have h0 : ((Equiv.addLeft (-k)).trans q) k = 0 := by
        simp only [Equiv.trans_apply, Equiv.coe_addLeft, neg_add_cancel, hq]
      have hk : ((Equiv.addLeft (-k)).trans q).symm 0 = k := by
        have := congrArg ((Equiv.addLeft (-k)).trans q).symm h0
        simpa using this.symm
      simp only [Equiv.trans_apply, Equiv.coe_addLeft, hk, neg_add_cancel_left]

theorem card_cyclicCycle (m : ℕ) :
    Fintype.card (CyclicCycle m) = (2 * m + 4).factorial := by
  have h1 := Fintype.card_congr (cycleEquiv m)
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at h1
  rw [Nat.factorial_succ] at h1
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m + 5) h1.symm

theorem cyclic_prob_eq {m : ℕ} (P : Cycle m → Prop)
    (hshift : ∀ (p : Cycle m) (s : Height m), P ((Equiv.addLeft s).trans p) ↔ P p) :
    ((univ.filter fun q : CyclicCycle m => P q.val).card : ℝ) /
        (Fintype.card (CyclicCycle m) : ℝ) =
      ((univ.filter P).card : ℝ) / (Fintype.card (Cycle m) : ℝ) := by
  have hcard : (univ.filter P).card = (2 * m + 5) * (univ.filter fun q : CyclicCycle m => P q.val).card := by
    have hbij : (univ.filter P).card =
        ((univ : Finset (Height m)) ×ˢ (univ.filter fun q : CyclicCycle m => P q.val)).card := by
      refine card_bij (fun p _ => cycleEquiv m p) ?_ ?_ ?_
      · intro p hp
        rw [mem_filter] at hp
        rw [mem_product, mem_filter]
        refine ⟨mem_univ _, mem_univ _, ?_⟩
        exact (hshift p (p.symm 0)).mpr hp.2
      · intro p₁ _ p₂ _ heq
        exact (cycleEquiv m).injective heq
      · rintro ⟨k, q⟩ hmem
        rw [mem_product, mem_filter] at hmem
        refine ⟨(cycleEquiv m).symm (k, q), ?_, (cycleEquiv m).apply_symm_apply _⟩
        rw [mem_filter]
        exact ⟨mem_univ _, (hshift q.val (-k)).mpr hmem.2.2⟩
    rw [hbij, card_product, card_univ, Fintype.card_fin]
  have htot : Fintype.card (Cycle m) = (2 * m + 5) * Fintype.card (CyclicCycle m) := by
    have h1 := Fintype.card_congr (cycleEquiv m)
    rw [Fintype.card_prod, Fintype.card_fin] at h1
    exact h1
  rw [hcard, htot]
  push_cast
  have hN : (2 * (m : ℝ) + 5) ≠ 0 := by positivity
  have hC : (Fintype.card (CyclicCycle m) : ℝ) ≠ 0 := by
    rw [card_cyclicCycle]; positivity
  field_simp [hN, hC]

private theorem hasExchange_shift_pos {m : ℕ} (p : Cycle m) (s : Height m) :
    hasExchange ((Equiv.addLeft s).trans p) ↔ hasExchange p := by
  have := hasExchange_shift p s 0
  have hp : p.trans (Equiv.addRight (0 : Height m)) = p := by ext x; simp
  rwa [hp] at this

/-! ### Section S4 estimates directly on uniform cyclic words and `HardPetal.Omega.Rigid` -/

/-- Explicit finite bound of Section S4 on uniform cyclic words and `HardPetal.Omega.Rigid`. -/
theorem cyclic_exchangeLoss {m : ℕ} (hm : 2 ≤ m) :
    let N : ℝ := 2 * m + 5
    ((univ.filter fun q : CyclicCycle m =>
        gapFree q.val ∧ ¬Rigid (toWord q.val)).card : ℝ) /
      (Fintype.card (CyclicCycle m) : ℝ) ≤
      N * (N + 2) / ((N - 2) * (N - 4) * (N - 6)) := by
  intro N
  let P : PetalProbability.Cycle m → Prop := fun p => gapFree p ∧ hasExchange p
  have hprob := cyclic_prob_eq P fun p s => by
    dsimp [P]; rw [gapFree_shift_pos, hasExchange_shift_pos]
  have hL : ((univ.filter fun q : CyclicCycle m => gapFree q.val ∧ ¬Rigid (toWord q.val)).card : ℝ) /
      (Fintype.card (CyclicCycle m) : ℝ) =
      ((loss m).card : ℝ) / (Fintype.card (PetalProbability.Cycle m) : ℝ) := by
    refine Eq.trans ?_ (Eq.trans hprob ?_)
    · apply congrArg (· / _); apply congrArg Nat.cast; apply congrArg Finset.card
      ext q; simp only [mem_filter, mem_univ, true_and, P, rigid_iff]; tauto
    · apply congrArg (· / _); apply congrArg Nat.cast; apply congrArg Finset.card
      ext p; simp [P, loss]
  rw [hL]
  exact exchangeLoss hm

/-- First-order asymptotic bound for `A_N` on uniform cyclic words: `|\Pr(A_N) - e^{-2}| ≤ 75 / N`. -/
theorem cyclic_gapFree_approx {m : ℕ} (hm : 2 ≤ m) :
    let N : ℝ := 2 * m + 5
    |((univ.filter fun q : CyclicCycle m => gapFree q.val).card : ℝ) /
        (Fintype.card (CyclicCycle m) : ℝ) - Real.exp (-2)| ≤ 75 / N := by
  intro N
  rw [cyclic_prob_eq gapFree gapFree_shift_pos]
  have hF : (Fintype.card (PetalProbability.Cycle m) : ℝ) = ((2 * m + 5).factorial : ℝ) := by
    simp [PetalProbability.Cycle, Height, Fintype.card_perm]
  have hset : (univ.filter (gapFree (m := m))) = gapFreeSet (2 * m + 5) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, gapFreeSet, gapFree, isGapFree]
  rw [hF, hset]
  have hg := gapFree_prob_approx (N := 2 * m + 5) (by omega)
  have hNcast : ((2 * m + 5 : ℕ) : ℝ) = N := by dsimp [N]; push_cast; ring
  rwa [hNcast] at hg

/-- Rigidity estimate of Section S4 on uniform cyclic words and `HardPetal.Omega.Rigid`:
    `|\Pr(R_N) - e^{-2}| ≤ 84 / N` for every odd `N = 2m + 5 ≥ 9`. -/
theorem cyclic_rigid_approx {m : ℕ} (hm : 2 ≤ m) :
    let N : ℝ := 2 * m + 5
    |((univ.filter fun q : CyclicCycle m => Rigid (toWord q.val)).card : ℝ) /
        (Fintype.card (CyclicCycle m) : ℝ) - Real.exp (-2)| ≤ 84 / N := by
  intro N
  let P : PetalProbability.Cycle m → Prop := fun p => gapFree p ∧ ¬hasExchange p
  have hprob := cyclic_prob_eq P fun p s => by
    dsimp [P]; rw [gapFree_shift_pos, hasExchange_shift_pos]
  have hL : ((univ.filter fun q : CyclicCycle m => Rigid (toWord q.val)).card : ℝ) /
      (Fintype.card (CyclicCycle m) : ℝ) =
      ((univ.filter fun p : PetalProbability.Cycle m => gapFree p ∧ ¬hasExchange p).card : ℝ) /
        (Fintype.card (PetalProbability.Cycle m) : ℝ) := by
    refine Eq.trans ?_ (Eq.trans hprob ?_)
    · apply congrArg (· / _); apply congrArg Nat.cast; apply congrArg Finset.card
      ext q; simp only [mem_filter, mem_univ, true_and, P, rigid_iff]
    · apply congrArg (· / _); apply congrArg Nat.cast; apply congrArg Finset.card
      ext p; simp [P]
  rw [hL]
  exact rigid_prob_approx hm

end
end PetalumaBridge

#print axioms PetalumaBridge.toWord_isPetalWord
#print axioms PetalumaBridge.rigid_iff
#print axioms PetalumaBridge.card_cyclicCycle
#print axioms PetalumaBridge.cyclic_exchangeLoss
#print axioms PetalumaBridge.cyclic_gapFree_approx
#print axioms PetalumaBridge.cyclic_rigid_approx
