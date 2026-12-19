import HardPetal.Basic
import HardPetal.Moves
import HardPetal.Obstruction

namespace HardPetal

/-- The dihedrally invariant linear petal word L_N(j) = 2j mod (2n+1). -/
def linearWord (n : Nat) : Word :=
  (List.range (2 * n + 1)).map (fun j => (2 * j) % (2 * n + 1))

@[simp] theorem linearWord_length (n : Nat) : (linearWord n).length = 2 * n + 1 := by
  simp [linearWord]

theorem linearWord_getElem (n i : Nat) (hi : i < (linearWord n).length) :
    (linearWord n)[i] = (2 * i) % (2 * n + 1) := by
  simp [linearWord]

theorem rotPos_linearWord_getElem (n k i : Nat) (hi : i < (rotPos k (linearWord n)).length) :
    (rotPos k (linearWord n))[i] = (2 * (i + k)) % (2 * n + 1) := by
  have hpos : 0 < (linearWord n).length := by simp [linearWord]
  rw [rotPos_getElem hpos k i hi]
  rw [linearWord_getElem]
  simp only [linearWord_length]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- R(L_{2n+1}) equals the cyclic shift of L_{2n+1} by n + 1 positions. -/
theorem rotHeight_linearWord (n : Nat) :
    rotHeight (linearWord n) = rotPos (n + 1) (linearWord n) := by
  apply List.ext_getElem
  · simp [rotHeight_length, rotPos_length, linearWord_length]
  · intro i h1 h2
    simp only [rotHeight, List.getElem_map, linearWord_length]
    rw [linearWord_getElem, rotPos_linearWord_getElem]
    have hmod : ((2 * i) % (2 * n + 1) + 1) % (2 * n + 1) = (2 * i + 1) % (2 * n + 1) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    have h2n : 2 * (i + (n + 1)) = (2 * i + 1) + (2 * n + 1) := by omega
    rw [h2n, Nat.add_mod_right]

/-- S(L_{2n+1}) equals the cyclic shift of L_{2n+1} by n + 1 positions. -/
theorem symWord_linearWord (n : Nat) :
    symWord (linearWord n) = rotPos (n + 1) (linearWord n) := by
  apply List.ext_getElem
  · simp [symWord_length, rotPos_length, linearWord_length]
  · intro i h1 h2
    have hi : i < 2 * n + 1 := by simpa [symWord_length, linearWord_length] using h1
    simp only [symWord, List.getElem_map, List.getElem_reverse, linearWord_length]
    rw [linearWord_getElem, rotPos_linearWord_getElem]
    let N := 2 * n + 1
    let x := (2 * (N - 1 - i)) % N
    let y := (2 * (i + (n + 1))) % N
    have hx : x < N := Nat.mod_lt _ (by omega)
    have hy : y < N := Nat.mod_lt _ (by omega)
    have hsum : (x + y) % N = N - 1 := by
      change ((2 * (N - 1 - i)) % N + (2 * (i + (n + 1))) % N) % N = N - 1
      rw [← Nat.add_mod]
      have hcalc : 2 * (N - 1 - i) + 2 * (i + (n + 1)) = N * 2 + (N - 1) := by
        dsimp [N]; omega
      rw [hcalc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [N]; omega)]
    have hxy : x + y = N - 1 := by
      have hlt : x + y < 2 * N := by omega
      by_cases hge : N ≤ x + y
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hsum
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hsum
        exact hsum
    change N - 1 - x = y
    omega

theorem mem_pairsAdj_consecutive (l : List Nat) (a b : Nat) (h : (a, b) ∈ pairsAdj l) :
    ∃ idx, ∃ hidx : idx + 1 < l.length, l[idx] = a ∧ l[idx + 1] = b := by
  match l with
  | [] => simp [pairsAdj] at h
  | [_] => simp [pairsAdj] at h
  | x :: y :: rest =>
    simp only [pairsAdj, List.mem_cons] at h
    rcases h with h0 | hrest
    · exact ⟨0, by simp, (Prod.ext_iff.mp h0).1.symm, (Prod.ext_iff.mp h0).2.symm⟩
    · obtain ⟨idx, hidx, ha, hb⟩ := mem_pairsAdj_consecutive rest a b hrest
      exact ⟨idx + 2, by simp; omega, by simpa using ha, by simpa using hb⟩

theorem linearWord_consecutive_step (n k idx : Nat) (hidx : idx + 1 < (rotPos k (linearWord n)).length) :
    (rotPos k (linearWord n))[idx + 1] = ((rotPos k (linearWord n))[idx]'(by omega) + 2) % (2 * n + 1) := by
  rw [rotPos_linearWord_getElem, rotPos_linearWord_getElem]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

/-- No cyclic shift of L_{2n+1} (for n >= 2) admits a T^- deletion. -/
theorem linearWord_no_TMinus (n : Nat) (hn : n ≥ 2) (k : Nat) {q : Word} :
    ¬ TMinusAtHead (rotPos k (linearWord n)) q := by
  rintro ⟨a, b, rest, heq, hab, _⟩
  have hlen : (rotPos k (linearWord n)).length = 2 * n + 1 := by simp [rotPos_length]
  have h1 : 1 < (rotPos k (linearWord n)).length := by omega
  have hstep := linearWord_consecutive_step n k 0 h1
  have ha : (rotPos k (linearWord n))[0]'(by omega) = a := by simp [heq]
  have hb : (rotPos k (linearWord n))[1]'h1 = b := by simp [heq]
  rw [ha, hb] at hstep
  have ha_lt : a < 2 * n + 1 := by
    rw [← ha, rotPos_linearWord_getElem]
    exact Nat.mod_lt _ (by omega)
  by_cases hlt : a + 2 < 2 * n + 1
  · rw [Nat.mod_eq_of_lt hlt] at hstep
    omega
  · have hge : 2 * n + 1 ≤ a + 2 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hstep
    omega

/-- No cyclic shift of L_{2n+1} (for n >= 2) admits an X-move at basepoint 0. -/
theorem linearWord_no_XMove (n : Nat) (hn : n ≥ 2) (k : Nat) {q : Word} :
    ¬ XMoveAtZero (rotPos k (linearWord n)) q := by
  rintro ⟨_, _, m, w, hmw, hwN, ⟨⟨u1, v1⟩, hmem1, hsp1⟩, ⟨⟨u2, v2⟩, hmem2, hsp2⟩, _, _⟩
  have hpair_prop : ∀ a b, (a, b) ∈ pairsAtZero (rotPos k (linearWord n)) →
      a < 2 * n + 1 ∧ b < 2 * n + 1 ∧ b = (a + 2) % (2 * n + 1) := by
    intro a b hmem
    unfold pairsAtZero at hmem
    split at hmem
    · simp at hmem
    · next x rest heq =>
      obtain ⟨idx, hidx, ha, hb⟩ := mem_pairsAdj_consecutive rest a b hmem
      have hlen : (rotPos k (linearWord n)).length = 2 * n + 1 := by simp [rotPos_length]
      have hidx' : idx + 1 + 1 < (rotPos k (linearWord n)).length := by
        have hrest_len : rest.length + 1 = (rotPos k (linearWord n)).length := by
          have := congrArg List.length heq
          simpa using this.symm
        omega
      have ha' : (rotPos k (linearWord n))[idx + 1]'(by omega) = a := by
        simpa [heq] using ha
      have hb' : (rotPos k (linearWord n))[idx + 1 + 1]'hidx' = b := by
        simpa [heq] using hb
      have hstep := linearWord_consecutive_step n k (idx + 1) hidx'
      rw [ha', hb'] at hstep
      have halt : a < 2 * n + 1 := by
        rw [← ha', rotPos_linearWord_getElem]; exact Nat.mod_lt _ (by omega)
      have hblt : b < 2 * n + 1 := by
        rw [hstep]; exact Nat.mod_lt _ (by omega)
      exact ⟨halt, hblt, hstep⟩
  obtain ⟨hu1, hv1, hstep1⟩ := hpair_prop u1 v1 hmem1
  obtain ⟨hu2, hv2, hstep2⟩ := hpair_prop u2 v2 hmem2
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp1 hsp2
  have hwrap : ∀ a b, a < 2 * n + 1 → b < 2 * n + 1 → b = (a + 2) % (2 * n + 1) →
      b = a + 2 ∨ (a = 2 * n - 1 ∧ b = 0) ∨ (a = 2 * n ∧ b = 1) := by
    intro a b ha hb hst
    by_cases hlt : a + 2 < 2 * n + 1
    · left; rw [Nat.mod_eq_of_lt hlt] at hst; exact hst
    · right
      have hge : 2 * n + 1 ≤ a + 2 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hst
      omega
  have hw1 := hwrap u1 v1 hu1 hv1 hstep1
  have hw2 := hwrap u2 v2 hu2 hv2 hstep2
  have hwN' : w + 1 < 2 * n + 1 := by simpa [rotPos_length, linearWord_length] using hwN
  rcases hsp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hsp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  omega

/-- Cap-N consequence of rigidity in Theorem 1.2. For part (1) see `Referee.firstDescentPeak`.
    For all n >= 2, no M-move sequence
    from L_{2n+1} within <= 2n+1 petals can reach any diagram with fewer than 2n+1 petals. -/
theorem linearWord_hard_all (n : Nat) (hn : n ≥ 2) (q : Word) (hq : q.length < 2 * n + 1) :
    ¬ ReachableBounded (2 * n + 1) (linearWord n) q := by
  intro hreach
  let Inv : Word → Prop := fun w => CyclicEq w (linearWord n)
  have hclosed : ∀ u v, Inv u → v.length ≤ 2 * n + 1 → StepM u v → Inv v := by
    intro u v hu hvlen hstep
    have hu_sym : CyclicEq (linearWord n) u := cyclicEq_symm hu
    rcases hu_sym with ⟨k, hk⟩
    subst hk
    cases hstep with
    | cyclic hc =>
      exact cyclicEq_trans (cyclicEq_symm hc) hu
    | rot =>
      rw [rotHeight_rotPos, rotHeight_linearWord, rotPos_add]
      exact cyclicEq_symm ⟨k + (n + 1), rfl⟩
    | sym =>
      have hs := symWord_rotPos k (linearWord n)
      rw [symWord_linearWord] at hs
      exact cyclicEq_trans hs (cyclicEq_symm ⟨n + 1, rfl⟩)
    | tPlus ht =>
      rcases ht with ⟨j, m, rev, hj, _, rfl⟩
      rw [tPlusAt_length _ j m rev hj, rotPos_length, linearWord_length] at hvlen
      omega
    | tMinus htm =>
      exact False.elim (linearWord_no_TMinus n hn k htm)
    | xMove hx =>
      exact False.elim (linearWord_no_XMove n hn k hx)
  have hqInv : Inv q := closed_set_unreachable Inv hclosed (cyclicEq_refl (linearWord n)) hreach
  have hqlen : q.length = 2 * n + 1 := by
    rw [cyclicEq_length hqInv, linearWord_length]
  omega

/-- Explicit pure-M0 reduction of L_7 = [0,2,4,6,1,3,5] to the 5-petal trefoil [0,3,1,4,2]
    through at most 9 petals. -/
theorem trefoil_L7_reduces :
    ReachableBounded 9 (linearWord 3) [0, 3, 1, 4, 2] := by
  have hL7 : linearWord 3 = [0, 2, 4, 6, 1, 3, 5] := by decide
  rw [hL7]
  exact reachable_of_verifyTranscriptB 9 [0, 2, 4, 6, 1, 3, 5] [0, 3, 1, 4, 2]
    [ .tPlus 4 0 true
    , .cyc 5, .xMove 1 7
    , .cyc 6, .tMinus
    , .cyc 3, .tMinus, .cyc 3
    ] (by decide)

/-- L_7 is an M-hard petal diagram of the trefoil with excess = 2. -/
theorem trefoil_L7_excess_two :
    ReachableBounded 9 (linearWord 3) [0, 3, 1, 4, 2] ∧
    ∀ q : Word, q.length < 7 → ¬ ReachableBounded 7 (linearWord 3) q :=
  ⟨trefoil_L7_reduces, linearWord_hard_all 3 (by decide)⟩

/-- Explicit 13-petal reduction of L_11 = T(2,-5) to the minimal 7-petal diagram [0,3,1,5,2,6,4]. -/
theorem L11_reduces :
    ReachableBounded 13 (linearWord 5) [0, 3, 1, 5, 2, 6, 4] := by
  have hL11 : linearWord 5 = [0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9] := by decide
  rw [hL11]
  exact reachable_of_verifyTranscriptB 13 [0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9] [0, 3, 1, 5, 2, 6, 4]
    [ .tPlus 0 0 true, .rot, .xMove 0 3, .cyc 2, .tMinus, .cyc 4, .tMinus
    , .tPlus 0 4 true, .xMove 3 6, .cyc 2, .tMinus, .cyc 4, .tMinus, .rot, .cyc 3
    ] (by decide)

theorem L11_excess_two :
    ReachableBounded 13 (linearWord 5) [0, 3, 1, 5, 2, 6, 4] ∧
    ∀ q : Word, q.length < 11 → ¬ ReachableBounded 11 (linearWord 5) q :=
  ⟨L11_reduces, linearWord_hard_all 5 (by decide)⟩

/-- Explicit 17-petal reduction of L_15 = T(2,-7) to the minimal 9-petal diagram [0,4,8,6,1,5,3,7,2]. -/
theorem L15_reduces :
    ReachableBounded 17 (linearWord 7) [0, 4, 8, 6, 1, 5, 3, 7, 2] := by
  have hL15 : linearWord 7 = [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13] := by decide
  rw [hL15]
  exact reachable_of_verifyTranscriptB 17
    [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13] [0, 4, 8, 6, 1, 5, 3, 7, 2]
    [ .tPlus 0 0 true, .rot, .xMove 0 3, .cyc 2, .tMinus, .cyc 6, .tMinus
    , .tPlus 0 4 true, .xMove 3 6, .cyc 2, .tMinus, .cyc 6, .tMinus
    , .tPlus 0 0 true, .rot, .cyc 3, .xMove 0 10, .cyc 12, .tMinus, .cyc 3, .tMinus, .cyc 5
    ] (by decide)

theorem L15_excess_two :
    ReachableBounded 17 (linearWord 7) [0, 4, 8, 6, 1, 5, 3, 7, 2] ∧
    ∀ q : Word, q.length < 15 → ¬ ReachableBounded 15 (linearWord 7) q :=
  ⟨L15_reduces, linearWord_hard_all 7 (by decide)⟩

/-- Every L_N = linearWord n is a valid odd-length petal permutation word. -/
theorem linearWord_isPetalWord (n : Nat) : IsPetalWord (linearWord n) := by
  let N := 2 * n + 1
  apply IsPetalWord.of_nodup_lt (by simp [linearWord_length]) (by simp [linearWord_length])
  · unfold linearWord
    apply nodup_map_lt_gen N (List.range N) List.nodup_range (fun x hx => List.mem_range.mp hx)
    intro x y hx hy heq
    have hmod_cases : ∀ z, z < N →
        (2 * z < N ∧ (2 * z) % N = 2 * z) ∨ (N ≤ 2 * z ∧ (2 * z) % N = 2 * z - N) := by
      intro z hz
      by_cases hlt : 2 * z < N
      · left; exact ⟨hlt, Nat.mod_eq_of_lt hlt⟩
      · right; have hge : N ≤ 2 * z := by omega
        exact ⟨hge, by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]⟩
    rcases hmod_cases x hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases hmod_cases y hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    rw [hx2, hy2] at heq <;> omega
  · intro x hx
    unfold linearWord at hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    rw [linearWord_length]
    exact Nat.mod_lt _ (by omega)

/-- Explicit seven-move (peak 13) reduction of L_9 = [0,2,4,6,8,1,3,5,7] to the minimal 7-petal
    T(2,5) torus knot diagram [0,2,5,1,4,6,3]. -/
theorem L9_reduces :
    ReachableBounded 13 (linearWord 4) [0, 2, 5, 1, 4, 6, 3] := by
  have hL9 : linearWord 4 = [0, 2, 4, 6, 8, 1, 3, 5, 7] := by decide
  rw [hL9]
  exact reachable_of_verifyTranscriptB 13 [0, 2, 4, 6, 8, 1, 3, 5, 7] [0, 2, 5, 1, 4, 6, 3]
    [ .tPlus 0 2 true, .tPlus 8 1 false, .cyc 9, .xMove 0 3, .cyc 7, .xMove 4 11
    , .cyc 2, .tMinus, .cyc 4, .tMinus, .tMinus, .cyc 4
    ] (by decide)

private theorem noX_TPlus_L9 :
    ∀ u ∈ [linearWord 4], ∀ j < 9, ∀ m ≤ 9, ∀ rev : Bool, ∀ s < 11,
      hasXMoveAtZeroB (rotPos s (tPlusAt u j m rev)) = false := by
  decide

theorem L9_super_rigid_locks :
    ∀ q : Word, q.length < 9 → ¬ ReachableBounded 11 (linearWord 4) q := by
  intro q hq
  exact super_rigid_locks_auto 9 (by decide) (by decide) [linearWord 4]
    (by
      intro u hu
      have hu_eq : u = linearWord 4 := by simpa using hu
      subst hu_eq
      exact ⟨linearWord_isPetalWord 4, by decide⟩)
    (by
      intro u hu
      have hu_eq : u = linearWord 4 := by simpa using hu
      subst hu_eq
      exact ⟨linearWord 4, by simp, cyclicEq_symm ⟨1, rfl⟩⟩)
    (by
      intro u hu
      have hu_eq : u = linearWord 4 := by simpa using hu
      subst hu_eq
      refine ⟨linearWord 4, by simp, ?_⟩
      rw [rotHeight_linearWord]
      exact cyclicEq_symm ⟨5, rfl⟩)
    (by
      intro u hu
      have hu_eq : u = linearWord 4 := by simpa using hu
      subst hu_eq
      refine ⟨linearWord 4, by simp, ?_⟩
      rw [symWord_linearWord]
      exact cyclicEq_symm ⟨5, rfl⟩)
    (by decide)
    (by decide)
    noX_TPlus_L9
    (by simp) hq

/-- L_9 is 1-step super-rigid at <= 11 petals and reduces to the minimal 7-petal
    T(2,5) torus knot [0, 2, 5, 1, 4, 6, 3] in 13 petals, proving e_M(L_9) = 4. -/
theorem L9_excess_four :
    ReachableBounded 13 (linearWord 4) [0, 2, 5, 1, 4, 6, 3] ∧
    ∀ q : Word, q.length < 9 → ¬ ReachableBounded 11 (linearWord 4) q :=
  ⟨L9_reduces, L9_super_rigid_locks⟩

/-- Explicit 17-petal reduction of L_13 = T(2,+7) to the minimal 9-petal diagram [0,2,7,3,5,1,6,8,4]. -/
theorem L13_reduces :
    ReachableBounded 17 (linearWord 6) [0, 2, 7, 3, 5, 1, 6, 8, 4] := by
  have hL13 : linearWord 6 = [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11] := by decide
  rw [hL13]
  exact reachable_of_verifyTranscriptB 17
    [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11] [0, 2, 7, 3, 5, 1, 6, 8, 4]
    [ .tPlus 0 2 true, .tPlus 9 3 true, .cyc 3, .xMove 4 15, .cyc 4, .tMinus, .cyc 6, .tMinus
    , .tPlus 1 4 false, .cyc 2, .xMove 3 6, .cyc 3, .xMove 6 13, .cyc 2, .tMinus, .cyc 4, .tMinus
    , .tPlus 9 2 false, .cyc 9, .xMove 0 3, .cyc 10, .xMove 0 10, .cyc 12, .tMinus
    , .tPlus 1 2 false, .cyc 12, .xMove 1 11, .cyc 8, .tMinus, .rot, .cyc 3, .tMinus
    ] (by decide)

private theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, decide_eq_true h]
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun ht => h (Nat.ble_eq.mp ht))
    rw [hf, decide_eq_false h]

private def gShiftFast (m x : Nat) : Nat :=
  if Nat.ble (x + 1) m then x else x + 2

private theorem gShiftFast_eq (m x : Nat) : gShiftFast m x = gShift m x := by
  unfold gShiftFast gShift
  by_cases h : x < m
  · have hb : Nat.ble (x + 1) m = true := Nat.ble_eq.mpr h
    simp [hb, h]
  · have hb : Nat.ble (x + 1) m = false := Bool.eq_false_iff.mpr (fun ht => h (Nat.ble_eq.mp ht))
    simp [hb, h]

private def tPlusAtFast (p : Word) (j m : Nat) (rev : Bool) : Word :=
  let gp := p.map (gShiftFast m)
  let pair := if rev then [m + 1, m] else [m, m + 1]
  gp.take j ++ pair ++ gp.drop j

private theorem tPlusAtFast_eq (p : Word) (j m : Nat) (rev : Bool) :
    tPlusAtFast p j m rev = tPlusAt p j m rev := by
  unfold tPlusAtFast tPlusAt
  have hmap : p.map (gShiftFast m) = p.map (gShift m) := by
    apply List.map_congr_left; intro x _; exact gShiftFast_eq m x
  rw [hmap]

private def validOtherPairFast (m w u v : Nat) : Bool :=
  samePair u v m (w + 1) || samePair u v (m + 1) w ||
  ((Nat.ble (m + 2) u && Nat.ble u (w - 1)) == (Nat.ble (m + 2) v && Nat.ble v (w - 1)))

private theorem validOtherPairFast_eq (m w u v : Nat) :
    validOtherPairFast m w u v = validOtherPair m w u v := by
  unfold validOtherPairFast validOtherPair
  have h1 : (Nat.ble (m + 2) u && Nat.ble u (w - 1)) = decide (m + 2 ≤ u && u ≤ w - 1) := by
    rw [ble_eq_decide, ble_eq_decide]; by_cases ha : m + 2 ≤ u <;> by_cases hb : u ≤ w - 1 <;> simp [ha, hb]
  have h2 : (Nat.ble (m + 2) v && Nat.ble v (w - 1)) = decide (m + 2 ≤ v && v ≤ w - 1) := by
    rw [ble_eq_decide, ble_eq_decide]; by_cases ha : m + 2 ≤ v <;> by_cases hb : v ≤ w - 1 <;> simp [ha, hb]
  rw [h1, h2]

private def isValidXMWFast (ps : List (Nat × Nat)) (N m w : Nat) : Bool :=
  Nat.ble (m + 2) w && Nat.ble (w + 2) N &&
  ps.any (fun uv => samePair uv.1 uv.2 m (w + 1)) &&
  ps.any (fun uv => samePair uv.1 uv.2 (m + 1) w) &&
  ps.all (fun uv => validOtherPairFast m w uv.1 uv.2)

private theorem isValidXMWFast_eq (ps : List (Nat × Nat)) (N m w : Nat) :
    isValidXMWFast ps N m w = isValidXMW ps N m w := by
  unfold isValidXMWFast isValidXMW
  have hw : Nat.ble (w + 2) N = decide (w + 1 < N) := ble_eq_decide (w + 2) N
  have hall : ps.all (fun uv => validOtherPairFast m w uv.1 uv.2) =
      ps.all (fun uv => validOtherPair m w uv.1 uv.2) := by
    induction ps with
    | nil => rfl
    | cons hd tl _ => simp [List.all_cons, validOtherPairFast_eq]
  rw [ble_eq_decide (m + 2) w, hw, hall]

private def hasXFast15B (p : Word) : Bool :=
  let ps := pairsAtZero p
  ps.any (fun uv =>
    let m := if Nat.ble uv.1 uv.2 then uv.1 else uv.2
    let hi := if Nat.ble uv.1 uv.2 then uv.2 else uv.1
    if hi == 0 then false else isValidXMWFast ps 15 m (hi - 1))

private theorem hasXMoveAtZeroB_eq_fast15 {p : Word} (hlen : p.length = 15) :
    hasXMoveAtZeroB p = hasXFast15B p := by
  unfold hasXMoveAtZeroB hasXFast15B
  rw [hlen]
  simp only [show (15 % 2 != 1 || decide (15 < 5)) = false by decide, Bool.false_eq_true, ↓reduceIte]
  let ps := pairsAtZero p
  change (ps.any fun uv => if max uv.1 uv.2 == 0 then false else isValidXMW ps 15 (min uv.1 uv.2) (max uv.1 uv.2 - 1)) =
    (ps.any fun uv =>
      let m := if Nat.ble uv.1 uv.2 then uv.1 else uv.2
      let hi := if Nat.ble uv.1 uv.2 then uv.2 else uv.1
      if hi == 0 then false else isValidXMWFast ps 15 m (hi - 1))
  have hfun : (fun (uv : Nat × Nat) => if max uv.1 uv.2 == 0 then false else isValidXMW ps 15 (min uv.1 uv.2) (max uv.1 uv.2 - 1)) =
      (fun (uv : Nat × Nat) =>
        let m := if Nat.ble uv.1 uv.2 then uv.1 else uv.2
        let hi := if Nat.ble uv.1 uv.2 then uv.2 else uv.1
        if hi == 0 then false else isValidXMWFast ps 15 m (hi - 1)) := by
    funext uv
    have hmin : (if Nat.ble uv.1 uv.2 then uv.1 else uv.2) = min uv.1 uv.2 := by
      rw [ble_eq_decide]; by_cases h : uv.1 ≤ uv.2
      · simp [h, Nat.min_eq_left h]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
    have hmax : (if Nat.ble uv.1 uv.2 then uv.2 else uv.1) = max uv.1 uv.2 := by
      rw [ble_eq_decide]; by_cases h : uv.1 ≤ uv.2
      · simp [h, Nat.max_eq_right h]
      · simp [h, Nat.max_eq_left (Nat.le_of_not_le h)]
    dsimp only
    rw [hmin, hmax, isValidXMWFast_eq]
  rw [hfun]

private def rotPos15Fast (s : Nat) (w : Word) : Word :=
  w.drop s ++ w.take s

private theorem rotPos15Fast_eq (s : Nat) (hs : s < 15) (w : Word) (hw : w.length = 15) :
    rotPos15Fast s w = rotPos s w := by
  unfold rotPos15Fast rotPos
  simp [hw, Nat.mod_eq_of_lt hs]

private def checkNoXTPlusL13At (js : List Nat) : Bool :=
  let u := [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11]
  js.all fun j =>
    (List.range 14).all fun m =>
      let w0 := tPlusAtFast u j m false
      let w1 := tPlusAtFast u j m true
      (List.range 15).all fun s =>
        !hasXFast15B (rotPos15Fast s w0) && !hasXFast15B (rotPos15Fast s w1)

private theorem checkNoXTPlusL13_0 : checkNoXTPlusL13At [0, 1, 2] = true := by decide
private theorem checkNoXTPlusL13_1 : checkNoXTPlusL13At [3, 4, 5] = true := by decide
private theorem checkNoXTPlusL13_2 : checkNoXTPlusL13At [6, 7, 8] = true := by decide
private theorem checkNoXTPlusL13_3 : checkNoXTPlusL13At [9, 10] = true := by decide
private theorem checkNoXTPlusL13_4 : checkNoXTPlusL13At [11, 12] = true := by decide

private theorem noX_TPlus_L13 :
    ∀ u ∈ [linearWord 6], ∀ j < 13, ∀ m ≤ 13, ∀ rev : Bool, ∀ s < 15,
      hasXMoveAtZeroB (rotPos s (tPlusAt u j m rev)) = false := by
  have hall : checkNoXTPlusL13At [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = true := by
    have h0 := checkNoXTPlusL13_0; have h1 := checkNoXTPlusL13_1
    have h2 := checkNoXTPlusL13_2; have h3 := checkNoXTPlusL13_3
    have h4 := checkNoXTPlusL13_4
    unfold checkNoXTPlusL13At at h0 h1 h2 h3 h4 ⊢
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h0 h1 h2 h3 h4 ⊢
    exact ⟨h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2, h4.1, h4.2⟩
  unfold checkNoXTPlusL13At at hall
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hall
  have hL13 : linearWord 6 = [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11] := by decide
  intro u hu j hj m hm rev s hs
  have hu_eq : u = [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11] := by
    rw [← hL13]; simpa using hu
  subst hu_eq
  have hj_mem : j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => simp
    | n + 13, h => omega
  have hw_len : (tPlusAt [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11] j m rev).length = 15 := by
    rw [tPlusAt_length _ _ _ _ (by simp; omega)]; rfl
  have hlen : (rotPos s (tPlusAt [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11] j m rev)).length = 15 := by
    rw [rotPos_length, hw_len]
  rw [hasXMoveAtZeroB_eq_fast15 hlen, ← rotPos15Fast_eq s hs _ hw_len, ← tPlusAtFast_eq]
  have hjm := hall j hj_mem m (by omega) s hs
  cases rev
  · exact hjm.1
  · exact hjm.2

theorem L13_super_rigid_locks :
    ∀ q : Word, q.length < 13 → ¬ ReachableBounded 15 (linearWord 6) q := by
  intro q hq
  exact super_rigid_locks_auto 13 (by decide) (by decide) [linearWord 6]
    (by
      intro u hu
      have hu_eq : u = linearWord 6 := by simpa using hu
      subst hu_eq
      exact ⟨linearWord_isPetalWord 6, by decide⟩)
    (by
      intro u hu
      have hu_eq : u = linearWord 6 := by simpa using hu
      subst hu_eq
      exact ⟨linearWord 6, by simp, cyclicEq_symm ⟨1, rfl⟩⟩)
    (by
      intro u hu
      have hu_eq : u = linearWord 6 := by simpa using hu
      subst hu_eq
      refine ⟨linearWord 6, by simp, ?_⟩
      rw [rotHeight_linearWord]
      exact cyclicEq_symm ⟨7, rfl⟩)
    (by
      intro u hu
      have hu_eq : u = linearWord 6 := by simpa using hu
      subst hu_eq
      refine ⟨linearWord 6, by simp, ?_⟩
      rw [symWord_linearWord]
      exact cyclicEq_symm ⟨7, rfl⟩)
    (by decide)
    (by decide)
    noX_TPlus_L13
    (by simp) hq

/-- L_13 is 1-step super-rigid at <= 15 petals and reduces to a minimal 9-petal diagram of T(2,+7)
    within 17 petals, proving e_M(L_13) = 4. -/
theorem L13_excess_four :
    ReachableBounded 17 (linearWord 6) [0, 2, 7, 3, 5, 1, 6, 8, 4] ∧
    ∀ q : Word, q.length < 13 → ¬ ReachableBounded 15 (linearWord 6) q :=
  ⟨L13_reduces, L13_super_rigid_locks⟩

end HardPetal
