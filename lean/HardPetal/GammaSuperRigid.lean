import HardPetal.Basic
import HardPetal.Moves
import HardPetal.Obstruction
import HardPetal.GammaData

namespace HardPetal

def Inv0 (w : Word) : Prop :=
  ∃ u ∈ orbitGamma, CyclicEq w u

def gen18 (um : Word × Nat) (j : Nat) (rev : Bool) (r : Nat) (flip : Bool) : Word :=
  let y := (tPlusAt um.1 j um.2 rev).map (fun x => (x + r) % 11)
  if flip then symWord y else y

def Inv1 (w : Word) : Prop :=
  ∃ um ∈ gammaUM18, ∃ j < 9, ∃ rev : Bool, ∃ r < 11, ∃ flip : Bool,
    CyclicEq w (gen18 um j rev r flip)

def InvGamma (w : Word) : Prop := Inv0 w ∨ Inv1 w

theorem tPlusFast_eq_tPlusAt (u : Word) (j m : Nat) (rev : Bool) :
    tPlusFast u j m rev = tPlusAt u j m rev := by
  unfold tPlusFast tPlusAt gShift
  have hmap : u.map (fun x => if Nat.ble m x then x + 2 else x) =
      u.map (fun x => if x < m then x else x + 2) := by
    apply List.map_congr_left
    intro x _
    by_cases hxm : x < m
    · have hf : Nat.ble m x = false := by
        cases hb : Nat.ble m x
        · rfl
        · have := Nat.ble_eq.mp hb; omega
      simp [hf, hxm]
    · have ht : Nat.ble m x = true := Nat.ble_eq.mpr (by omega)
      simp [ht, hxm]
  rw [hmap]

-- ---------- List & tPlusAt algebraic lemmas ----------

theorem take_add' (i j : Nat) (L : List α) : L.take (i + j) = L.take i ++ (L.drop i).take j := by
  induction i generalizing L with
  | zero => simp
  | succ i ih =>
    cases L with
    | nil => simp
    | cons x xs =>
      rw [Nat.succ_add, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, ih xs, List.cons_append]

theorem rotPos_eq_drop_append_take (k : Nat) (L : List Nat) (h : L.length > 0) :
    rotPos k L = L.drop (k % L.length) ++ L.take (k % L.length) := by
  unfold rotPos
  have hne : L.length ≠ 0 := Nat.ne_of_gt h
  simp [hne]

theorem rotPos_append_swap (A B : List Nat) (hA : A.length > 0 ∨ B.length > 0) :
    rotPos A.length (A ++ B) = B ++ A := by
  have hlen : (A ++ B).length = A.length + B.length := List.length_append
  have hne : (A ++ B).length ≠ 0 := by omega
  by_cases hB : B.length = 0
  · have hB0 : B = [] := List.length_eq_zero_iff.mp hB
    subst hB0
    have ha : A.length > 0 := by omega
    unfold rotPos
    simp [Nat.ne_of_gt ha]
  · have hlt : A.length < A.length + B.length := by omega
    have hle : A.length ≤ A.length := Nat.le_refl _
    unfold rotPos
    rw [hlen, Nat.mod_eq_of_lt hlt, List.drop_append_of_le_length hle, List.take_append_of_le_length hle,
        List.drop_of_length_le hle, List.take_of_length_le hle, List.nil_append]
    split
    · omega
    · rfl

def insertPair (j : Nat) (pair L : List Nat) : List Nat :=
  L.take j ++ pair ++ L.drop j

theorem insertPair_rotPos (L pair : List Nat) (hL : L.length = 9) (hp : pair.length = 2)
    (k j : Nat) (hj : j ≤ 9) :
    ∃ j' < 9, CyclicEq (insertPair j pair (rotPos k L)) (insertPair j' pair L) := by
  let r := k % 9
  have hr : r < 9 := Nat.mod_lt k (by omega)
  rw [rotPos_eq_drop_append_take k L (by omega)]
  simp only [hL]
  change ∃ j' < 9, CyclicEq (insertPair j pair (L.drop r ++ L.take r)) (insertPair j' pair L)
  unfold insertPair
  have hlen_drop : (L.drop r).length = 9 - r := by simp [List.length_drop, hL]
  have hlen_take : (L.take r).length = r := by simp [List.length_take, hL]; omega
  by_cases hj_le : j ≤ 9 - r
  · have htake : (L.drop r ++ L.take r).take j = (L.drop r).take j := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : (L.drop r ++ L.take r).drop j = (L.drop r).drop j ++ L.take r := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [htake, hdrop]
    have htakeL : L.take (r + j) = L.take r ++ (L.drop r).take j := take_add' r j L
    have hdropL : L.drop (r + j) = (L.drop r).drop j := by
      simp [List.drop_drop, Nat.add_comm]
    by_cases hj_lt : j < 9 - r
    · refine ⟨r + j, by omega, ?_⟩
      have hlen_pre : ((L.drop r).take j ++ pair ++ (L.drop r).drop j).length = 11 - r := by
        simp [List.length_append, List.length_take, List.length_drop, hL, hp]; omega
      refine ⟨11 - r, ?_⟩
      have hsw := rotPos_append_swap ((L.drop r).take j ++ pair ++ (L.drop r).drop j) (L.take r) (by left; omega)
      rw [hlen_pre] at hsw
      have heq1 : (L.drop r).take j ++ pair ++ ((L.drop r).drop j ++ L.take r) =
          ((L.drop r).take j ++ pair ++ (L.drop r).drop j) ++ L.take r := by simp [List.append_assoc]
      rw [heq1, hsw, htakeL, hdropL]
      simp [List.append_assoc]
    · have hj_eq : j = 9 - r := by omega
      subst hj_eq
      refine ⟨0, by omega, ?_⟩
      simp only [List.take_zero, List.nil_append, List.drop_zero]
      have hd_take : (L.drop r).take (9 - r) = L.drop r := List.take_of_length_le (by omega)
      have hd_drop : (L.drop r).drop (9 - r) = [] := List.drop_of_length_le (by omega)
      rw [hd_take, hd_drop, List.nil_append]
      refine ⟨9 - r, ?_⟩
      have hsw := rotPos_append_swap (L.drop r) (pair ++ L.take r) (by left; omega)
      rw [hlen_drop] at hsw
      have heq2 : (L.drop r ++ pair) ++ L.take r = L.drop r ++ (pair ++ L.take r) := List.append_assoc _ _ _
      rw [heq2, hsw]
      simp [List.append_assoc, List.take_append_drop]
  · let j' := j - (9 - r)
    have hj'_lt : j' < 9 := by omega
    refine ⟨j', hj'_lt, ?_⟩
    have htake : (L.drop r ++ L.take r).take j = L.drop r ++ (L.take r).take j' := by
      rw [List.take_append, List.take_of_length_le (by omega), hlen_drop]
    have hdrop : (L.drop r ++ L.take r).drop j = (L.take r).drop j' := by
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen_drop]
    rw [htake, hdrop]
    have htakeL : L.take j' = (L.take r).take j' := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hdropL : L.drop j' = (L.take r).drop j' ++ L.drop r := by
      have hrl := List.take_append_drop r L
      have hd := congrArg (List.drop j') hrl
      rw [List.drop_append] at hd
      have hsub0 : j' - (L.take r).length = 0 := by rw [hlen_take]; omega
      simp only [hsub0, List.drop_zero] at hd
      exact hd.symm
    refine ⟨9 - r, ?_⟩
    have hsw := rotPos_append_swap (L.drop r) ((L.take r).take j' ++ pair ++ (L.take r).drop j') (by left; omega)
    rw [hlen_drop] at hsw
    have heq1 : (L.drop r ++ (L.take r).take j') ++ pair ++ (L.take r).drop j' =
        L.drop r ++ ((L.take r).take j' ++ pair ++ (L.take r).drop j') := by simp [List.append_assoc]
    rw [heq1, hsw, htakeL, hdropL]
    simp [List.append_assoc]

theorem rotPos_map (k : Nat) (p : Word) (f : Nat → Nat) :
    (rotPos k p).map f = rotPos k (p.map f) := by
  unfold rotPos
  by_cases hp : p.length = 0
  · have hp0 : p = [] := List.length_eq_zero_iff.mp hp
    subst hp0; simp
  · simp [hp, List.map_append, List.map_drop, List.map_take]

theorem tPlusAt_rotPos_cyclicEq (u : Word) (hu : u.length = 9) (k j m : Nat) (hj : j ≤ 9) (rev : Bool) :
    ∃ j' < 9, CyclicEq (tPlusAt (rotPos k u) j m rev) (tPlusAt u j' m rev) := by
  unfold tPlusAt
  rw [rotPos_map]
  have hlen : (u.map (gShift m)).length = 9 := by simp [hu]
  have hplen : (if rev then [m + 1, m] else [m, m + 1]).length = 2 := by cases rev <;> simp
  exact insertPair_rotPos (u.map (gShift m)) _ hlen hplen k j hj

theorem symWord_symWord (z : Word) (hz : ∀ x ∈ z, x < z.length) :
    symWord (symWord z) = z := by
  unfold symWord
  simp only [List.length_map, List.length_reverse, List.map_reverse, List.reverse_reverse, List.map_map]
  have hcongr : z.map ((fun x => z.length - 1 - x) ∘ (fun x => z.length - 1 - x)) = z.map id := by
    apply List.map_congr_left
    intro x hx
    have := hz x hx
    dsimp [Function.comp]
    omega
  rw [hcongr, List.map_id]

theorem rotHeight_map_addMod11 (z : Word) (hlen : z.length = 11) (r : Nat) :
    rotHeight (z.map (fun x => (x + r) % 11)) = z.map (fun x => (x + (r + 1) % 11) % 11) := by
  unfold rotHeight
  simp only [List.length_map, hlen, List.map_map]
  apply List.map_congr_left
  intro x _
  dsimp [Function.comp]
  change ((x + r) % 11 + 1) % 11 = (x + (r + 1) % 11) % 11
  rw [Nat.add_mod ((x + r) % 11) 1 11, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod x ((r + 1) % 11) 11, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem symWord_map_addMod11 (z : Word) (hlen : z.length = 11) (r : Nat) :
    rotHeight (symWord (z.map (fun x => (x + r) % 11))) =
      symWord (z.map (fun x => (x + (r + 10) % 11) % 11)) := by
  unfold rotHeight symWord
  simp only [List.length_map, List.length_reverse, hlen, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  dsimp [Function.comp]
  let a := (x + r) % 11
  have ha : a < 11 := Nat.mod_lt _ (by omega)
  have hmod : (x + (r + 10) % 11) % 11 = (a + 10) % 11 := by
    change (x + (r + 10) % 11) % 11 = ((x + r) % 11 + 10) % 11
    rw [Nat.add_mod x ((r + 10) % 11) 11, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((x + r) % 11) 10 11, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  rw [hmod]
  change (10 - a + 1) % 11 = 10 - (a + 10) % 11
  by_cases ha0 : a = 0
  · rw [ha0]
  · have hge : 11 ≤ a + 10 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem tPlusAt_rotHeight (u : Word) (hu : ∀ x ∈ u, x < 9) (j m : Nat) (hm : 1 ≤ m ∧ m ≤ 9) (rev : Bool) :
    tPlusAt (u.map (fun x => (x + 1) % 9)) j m rev =
    (tPlusAt u j (m - 1) rev).map (fun x => (x + 1) % 11) := by
  unfold tPlusAt
  simp only [List.map_append, List.map_take, List.map_drop, List.map_map]
  have hp : (if rev then [m + 1, m] else [m, m + 1]) =
      (if rev then [m - 1 + 1, m - 1] else [m - 1, m - 1 + 1]).map (fun x => (x + 1) % 11) := by
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    · have h1 : (m - 1 + 1) % 11 = m := by rw [Nat.sub_add_cancel hm.1]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (m - 1 + 1 + 1) % 11 = m + 1 := by rw [Nat.sub_add_cancel hm.1]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
    · have h1 : (m - 1 + 1) % 11 = m := by rw [Nat.sub_add_cancel hm.1]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (m - 1 + 1 + 1) % 11 = m + 1 := by rw [Nat.sub_add_cancel hm.1]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
  have hgp : u.map (gShift m ∘ fun x => (x + 1) % 9) =
      u.map ((fun x => (x + 1) % 11) ∘ gShift (m - 1)) := by
    apply List.map_congr_left
    intro x hx
    have hx9 := hu x hx
    dsimp [Function.comp, gShift]
    by_cases hx8 : x = 8
    · subst hx8
      have h0 : (8 + 1) % 9 = 0 := by decide
      rw [h0]
      have h1 : 0 < m := by omega
      have h2 : ¬ (8 < m - 1) := by omega
      simp [h1, h2]
    · have hlt9 : x + 1 < 9 := by omega
      rw [Nat.mod_eq_of_lt hlt9]
      by_cases h1 : x + 1 < m
      · have h2 : x < m - 1 := by omega
        simp only [h1, ↓reduceIte, h2]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      · have h2 : ¬ (x < m - 1) := by omega
        simp only [h1, ↓reduceIte, h2]
        rw [Nat.mod_eq_of_lt (by omega)]
  rw [hgp, hp]

theorem symWord_tPlusAt (u : Word) (hlen : u.length = 9) (hu : ∀ x ∈ u, x < 9)
    (j m : Nat) (hj : j ≤ 9) (hm : m ≤ 9) (rev : Bool) :
    tPlusAt (symWord u) j m rev = symWord (tPlusAt u (9 - j) (9 - m) rev) := by
  unfold tPlusAt symWord
  simp only [hlen]
  have hlen_rhs : (tPlusAt u (9 - j) (9 - m) rev).length = 11 := by
    rw [tPlusAt_length u (9 - j) (9 - m) rev (by omega), hlen]
  have hlen_rhs' : ((u.map (gShift (9 - m))).take (9 - j) ++
      (if rev then [9 - m + 1, 9 - m] else [9 - m, 9 - m + 1]) ++
      (u.map (gShift (9 - m))).drop (9 - j)).length = 11 := hlen_rhs
  change ((u.reverse.map (fun x => 9 - 1 - x)).map (gShift m)).take j ++
      (if rev then [m + 1, m] else [m, m + 1]) ++
      ((u.reverse.map (fun x => 9 - 1 - x)).map (gShift m)).drop j =
    ((u.map (gShift (9 - m))).take (9 - j) ++ (if rev then [9 - m + 1, 9 - m] else [9 - m, 9 - m + 1]) ++
      (u.map (gShift (9 - m))).drop (9 - j)).reverse.map (fun x =>
      ((u.map (gShift (9 - m))).take (9 - j) ++ (if rev then [9 - m + 1, 9 - m] else [9 - m, 9 - m + 1]) ++
      (u.map (gShift (9 - m))).drop (9 - j)).length - 1 - x)
  rw [hlen_rhs']
  simp only [List.reverse_append, List.map_append, List.append_assoc]
  have hmap_shift : (u.reverse.map (fun x => 9 - 1 - x)).map (gShift m) =
      (u.map (gShift (9 - m))).reverse.map (fun x => 11 - 1 - x) := by
    simp only [List.map_reverse, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx9 : x < 9 := hu x hx
    dsimp [Function.comp, gShift]
    by_cases hxm : x < 9 - m
    · have hm2 : ¬ (9 - 1 - x < m) := by omega
      simp [hxm, hm2]; omega
    · have hm2 : 9 - 1 - x < m := by omega
      simp [hxm, hm2]
  have hrev_take : ∀ (L : List Nat), L.length = 9 → (L.reverse).take j = (L.drop (9 - j)).reverse := by
    intro L hL
    have h2 : L.take (9 - j) ++ L.drop (9 - j) = L := List.take_append_drop (9 - j) L
    have heq := congrArg List.reverse h2
    rw [List.reverse_append] at heq
    rw [← heq, List.take_append_of_le_length]
    · rw [List.take_of_length_le]
      simp [List.length_drop, hL]; omega
    · simp [List.length_drop, hL]; omega
  have hrev_drop : ∀ (L : List Nat), L.length = 9 → (L.reverse).drop j = (L.take (9 - j)).reverse := by
    intro L hL
    have h2 : L.take (9 - j) ++ L.drop (9 - j) = L := List.take_append_drop (9 - j) L
    have heq := congrArg List.reverse h2
    rw [List.reverse_append] at heq
    rw [← heq, List.drop_append_of_le_length, List.drop_of_length_le]
    · simp
    · simp [List.length_drop, hL]; omega
    · simp [List.length_drop, hL]; omega
  rw [hmap_shift]
  have hLlen : ((u.map (gShift (9 - m))).map (fun x => 11 - 1 - x)).length = 9 := by simp [hlen]
  have hmp1 : (u.map (gShift (9 - m))).reverse.map (fun x => 11 - 1 - x) =
      ((u.map (gShift (9 - m))).map (fun x => 11 - 1 - x)).reverse := by rw [List.map_reverse]
  rw [hmp1, hrev_take _ hLlen, hrev_drop _ hLlen]
  have hrev1 : ([9 - m + 1, 9 - m] : List Nat).reverse = [9 - m, 9 - m + 1] := rfl
  have hrev2 : ([9 - m, 9 - m + 1] : List Nat).reverse = [9 - m + 1, 9 - m] := rfl
  have hp_eq : (if rev then [m + 1, m] else [m, m + 1]) =
      (if rev then [9 - m + 1, 9 - m] else [9 - m, 9 - m + 1]).reverse.map (fun x => 11 - 1 - x) := by
    cases rev
    · have h1 : m = 11 - 1 - (9 - m + 1) := by omega
      have h2 : m + 1 = 11 - 1 - (9 - m) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, hrev2, List.map_cons, List.map_nil, ← h1, ← h2]
    · have h1 : m + 1 = 11 - 1 - (9 - m) := by omega
      have h2 : m = 11 - 1 - (9 - m + 1) := by omega
      simp only [↓reduceIte, hrev1, List.map_cons, List.map_nil, ← h1, ← h2]
  rw [hp_eq]
  simp only [List.map_reverse, List.map_drop, List.map_take]

-- ---------- Symmetry of TMinusAtHead and XMoveAtZero under symWord ----------

theorem symWord_TMinus {p v : Word} (hp : p.length = 11) (hlt : ∀ x ∈ p, x < 11)
    (hnd : p.Nodup) (htm : TMinusAtHead p v) : TMinusAtHead (rotPos 9 (symWord p)) (symWord v) := by
  rcases htm with ⟨a, b, rest, rfl, hab, rfl⟩
  have hrest_len : rest.length = 9 := by simp at hp; omega
  have hrest11 : ∀ x ∈ rest, x < 11 := fun x hx => hlt x (by simp [hx])
  have hnd_a : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
  have hnd_b : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hsym : symWord (a :: b :: rest) = rest.reverse.map (fun x => 10 - x) ++ [10 - b, 10 - a] := by
    unfold symWord
    simp only [hp, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  have hrot : rotPos 9 (symWord (a :: b :: rest)) = [10 - b, 10 - a] ++ rest.reverse.map (fun x => 10 - x) := by
    rw [hsym]
    have hsw := rotPos_append_swap (rest.reverse.map (fun x => 10 - x)) [10 - b, 10 - a] (by right; simp)
    simpa [hrest_len] using hsw
  rw [hrot]
  refine ⟨10 - b, 10 - a, rest.reverse.map (fun x => 10 - x), rfl, ?_, ?_⟩
  · have ha11 : a < 11 := hlt a (by simp)
    have hb11 : b < 11 := hlt b (by simp)
    rcases hab with h1 | h1
    · left; omega
    · right; omega
  · unfold symWord
    simp only [List.length_map, hrest_len, List.map_reverse, List.map_map]
    refine congrArg List.reverse (List.map_congr_left ?_)
    intro x hx
    have hx11 := hrest11 x hx
    have ha11 : a < 11 := hlt a (by simp)
    have hb11 : b < 11 := hlt b (by simp)
    have hxa : x ≠ a := fun h => hnd_a (List.mem_cons_of_mem b (h ▸ hx))
    have hxb : x ≠ b := fun h => hnd_b (h ▸ hx)
    dsimp [Function.comp]
    by_cases hxmin : x < min a b
    · have hm2 : ¬ (10 - x < min (10 - b) (10 - a)) := by omega
      simp [hxmin, hm2]; omega
    · have hm2 : 10 - x < min (10 - b) (10 - a) := by omega
      simp [hxmin, hm2]; omega

theorem mem_pairsAdj_mem (L : List Nat) (u v : Nat) (h : (u, v) ∈ pairsAdj L) :
    u ∈ L ∧ v ∈ L := by
  match L with
  | [] => simp [pairsAdj] at h
  | [_] => simp [pairsAdj] at h
  | x :: y :: rest =>
    simp only [pairsAdj, List.mem_cons] at h
    rcases h with h0 | hrest
    · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp⟩
    · obtain ⟨hu, hv⟩ := mem_pairsAdj_mem rest u v hrest
      exact ⟨by simp [hu], by simp [hv]⟩

theorem pairsAdj_append_even (A B : List Nat) (hA : A.length % 2 = 0) :
    pairsAdj (A ++ B) = pairsAdj A ++ pairsAdj B := by
  match A with
  | [] => simp [pairsAdj]
  | [_] => simp at hA
  | x :: y :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at hA; omega
    simp only [List.cons_append, pairsAdj]
    rw [pairsAdj_append_even rest B hrest]

theorem pairsAdj_reverse_map (L : List Nat) (hL : L.length % 2 = 0) (f : Nat → Nat) :
    pairsAdj (L.reverse.map f) = (pairsAdj L).reverse.map (fun uv => (f uv.2, f uv.1)) := by
  match L with
  | [] => simp [pairsAdj]
  | [_] => simp at hL
  | x :: y :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at hL; omega
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, pairsAdj]
    have hlen_rev : (rest.reverse.map f).length % 2 = 0 := by simpa using hrest
    have happ : rest.reverse.map f ++ [f y] ++ [f x] = rest.reverse.map f ++ [f y, f x] := by simp
    rw [happ, pairsAdj_append_even _ [f y, f x] hlen_rev]
    rw [pairsAdj_reverse_map rest hrest f]
    simp [pairsAdj]

theorem symWord_XMove {p q : Word} (hp : p.length = 11) (hlt : ∀ x ∈ p, x < 11)
    (hx : XMoveAtZero p q) : ∃ q', XMoveAtZero (rotPos 10 (symWord p)) q' := by
  rcases hx with ⟨_, _, m, w, hmw, hwN, ⟨⟨u1, v1⟩, hmem1, hsp1⟩, ⟨⟨u2, v2⟩, hmem2, hsp2⟩, hall, _⟩
  rw [hp] at hwN
  cases p with
  | nil => simp at hp
  | cons a0 rest =>
    have hrest_len : rest.length = 10 := by simp at hp; omega
    have hsym : symWord (a0 :: rest) = rest.reverse.map (fun x => 10 - x) ++ [10 - a0] := by
      unfold symWord
      simp only [hp, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    have hrot : rotPos 10 (symWord (a0 :: rest)) = (10 - a0) :: rest.reverse.map (fun x => 10 - x) := by
      rw [hsym]
      have hsw := rotPos_append_swap (rest.reverse.map (fun x => 10 - x)) [10 - a0] (by right; simp)
      simpa [hrest_len] using hsw
    rw [hrot]
    have hu1_11 : u1 < 11 := hlt u1 (by simp [(mem_pairsAdj_mem rest u1 v1 hmem1).1])
    have hv1_11 : v1 < 11 := hlt v1 (by simp [(mem_pairsAdj_mem rest u1 v1 hmem1).2])
    have hu2_11 : u2 < 11 := hlt u2 (by simp [(mem_pairsAdj_mem rest u2 v2 hmem2).1])
    have hv2_11 : v2 < 11 := hlt v2 (by simp [(mem_pairsAdj_mem rest u2 v2 hmem2).2])
    let m' := 9 - w
    let w' := 9 - m
    refine ⟨_, by simp [hrest_len], by simp [hrest_len], m', w', by omega, by simp [hrest_len]; omega, ?_, ?_, ?_, rfl⟩
    · refine ⟨(10 - v1, 10 - u1), ?_, ?_⟩
      · change (10 - v1, 10 - u1) ∈ pairsAdj (rest.reverse.map (fun x => 10 - x))
        rw [pairsAdj_reverse_map rest (by omega) (fun x => 10 - x), List.mem_map]
        exact ⟨(u1, v1), List.mem_reverse.mpr hmem1, rfl⟩
      · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp1 ⊢
        rcases hsp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; constructor <;> omega
        · right; constructor <;> omega
    · refine ⟨(10 - v2, 10 - u2), ?_, ?_⟩
      · change (10 - v2, 10 - u2) ∈ pairsAdj (rest.reverse.map (fun x => 10 - x))
        rw [pairsAdj_reverse_map rest (by omega) (fun x => 10 - x), List.mem_map]
        exact ⟨(u2, v2), List.mem_reverse.mpr hmem2, rfl⟩
      · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp2 ⊢
        rcases hsp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; constructor <;> omega
        · right; constructor <;> omega
    · intro uv huv
      change uv ∈ pairsAdj (rest.reverse.map (fun x => 10 - x)) at huv
      rw [pairsAdj_reverse_map rest (by omega) (fun x => 10 - x), List.mem_map] at huv
      rcases huv with ⟨⟨u, v⟩, huv_rev, rfl⟩
      have huv_mem : (u, v) ∈ pairsAtZero (a0 :: rest) := List.mem_reverse.mp huv_rev
      have hval := hall (u, v) huv_mem
      have hu11 : u < 11 := hlt u (by simp [(mem_pairsAdj_mem rest u v huv_mem).1])
      have hv11 : v < 11 := hlt v (by simp [(mem_pairsAdj_mem rest u v huv_mem).2])
      simp only [validOtherPair, samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hval ⊢
      rcases hval with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | heq)
      · left; left; left; exact ⟨by omega, by omega⟩
      · left; left; right; exact ⟨by omega, by omega⟩
      · left; right; left; exact ⟨by omega, by omega⟩
      · left; right; right; exact ⟨by omega, by omega⟩
      · right
        simp only [decide_eq_true_eq] at heq ⊢
        have hleft : decide (m' + 2 ≤ 10 - v ∧ 10 - v ≤ w' - 1) = decide (m + 2 ≤ v ∧ v ≤ w - 1) := by
          by_cases hA : m + 2 ≤ v ∧ v ≤ w - 1 <;>
            by_cases hB : m' + 2 ≤ 10 - v ∧ 10 - v ≤ w' - 1 <;>
            simp [hA, hB] <;> omega
        have hright : decide (m' + 2 ≤ 10 - u ∧ 10 - u ≤ w' - 1) = decide (m + 2 ≤ u ∧ u ≤ w - 1) := by
          by_cases hA : m + 2 ≤ u ∧ u ≤ w - 1 <;>
            by_cases hB : m' + 2 ≤ 10 - u ∧ 10 - u ≤ w' - 1 <;>
            simp [hA, hB] <;> omega
        rw [hleft, hright, heq]

-- ---------- Soundness of fast X-move and TMinus checkers ----------

theorem samePairFast_iff (u v a b : Nat) : samePairFast u v a b = samePair u v a b := by
  unfold samePairFast samePair
  rfl

theorem pairOKFast_of_validOtherPair {m w u v : Nat} (hmw : m + 2 ≤ w)
    (h : validOtherPair m w u v = true) : pairOKFast (m + 2) (w - 1) (u, v) = true := by
  simp only [validOtherPair, samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold pairOKFast
  have hb_eq : ∀ b1 b2 : Bool, Bool.beq b1 b2 = true ↔ (b1 = true ↔ b2 = true) := by
    intro b1 b2; cases b1 <;> cases b2 <;> decide
  rw [hb_eq]
  simp only [Bool.and_eq_true, Nat.ble_eq]
  rcases h with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | heq)
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega
  · by_cases h1 : m + 2 ≤ u ∧ u ≤ w - 1 <;> by_cases h2 : m + 2 ≤ v ∧ v ≤ w - 1
    · simp [h1, h2]
    · simp [h1, h2] at heq
    · simp [h1, h2] at heq
    · simp [h1, h2]

theorem tryEdgeAt0_of_hit {m w a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Nat}
    (hmw : m + 2 ≤ w) (hw10 : w + 1 ≤ 10)
    (h1 : samePair a1 b1 m (w + 1) = true)
    (h2 : samePair a2 b2 (m + 1) w = true ∨ samePair a3 b3 (m + 1) w = true ∨
          samePair a4 b4 (m + 1) w = true ∨ samePair a5 b5 (m + 1) w = true)
    (ha2 : validOtherPair m w a2 b2 = true) (ha3 : validOtherPair m w a3 b3 = true)
    (ha4 : validOtherPair m w a4 b4 = true) (ha5 : validOtherPair m w a5 b5 = true) :
    tryEdgeAt0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 = true := by
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  have h2L : ((samePair a2 b2 (m + 1) w = true ∨ samePair a3 b3 (m + 1) w = true) ∨
      samePair a4 b4 (m + 1) w = true) ∨ samePair a5 b5 (m + 1) w = true := by
    rcases h2 with h | h | h | h <;> simp [h]
  unfold tryEdgeAt0
  dsimp only
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    have hb1 : Nat.ble m (w + 1) = true := Nat.ble_eq.mpr (by omega)
    have hb2 : Nat.ble (m + 3) (w + 1) = true := Nat.ble_eq.mpr (by omega)
    have hb3 : Nat.ble (w + 1) 10 = true := Nat.ble_eq.mpr hw10
    simp only [hb1, ↓reduceIte, hb2, hb3, Bool.and_true, Nat.add_sub_cancel,
      Bool.and_eq_true, Bool.or_eq_true, samePairFast_iff]
    exact ⟨⟨⟨⟨h2L, pairOKFast_of_validOtherPair hmw ha2⟩,
      pairOKFast_of_validOtherPair hmw ha3⟩,
      pairOKFast_of_validOtherPair hmw ha4⟩,
      pairOKFast_of_validOtherPair hmw ha5⟩
  · rw [ha, hb]
    have hb1 : Nat.ble (w + 1) m = false := by
      cases h : Nat.ble (w + 1) m
      · rfl
      · have := Nat.ble_eq.mp h; omega
    have hb2 : Nat.ble (m + 3) (w + 1) = true := Nat.ble_eq.mpr (by omega)
    have hb3 : Nat.ble (w + 1) 10 = true := Nat.ble_eq.mpr hw10
    simp only [hb1, Bool.false_eq_true, ↓reduceIte, hb2, hb3, Bool.and_true, Nat.add_sub_cancel,
      Bool.and_eq_true, Bool.or_eq_true, samePairFast_iff]
    exact ⟨⟨⟨⟨h2L, pairOKFast_of_validOtherPair hmw ha2⟩,
      pairOKFast_of_validOtherPair hmw ha3⟩,
      pairOKFast_of_validOtherPair hmw ha4⟩,
      pairOKFast_of_validOtherPair hmw ha5⟩

theorem hasXRot5_sound (x0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Nat)
    (h : hasXRot5 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 = false) :
    ¬ ∃ q, XMoveAtZero [x0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] q := by
  rintro ⟨q, _, _, m, w, hmw, hwN, ⟨uv1, hmem1, hsp1⟩, ⟨uv2, hmem2, hsp2⟩, hall, _⟩
  simp only [List.length_cons, List.length_nil] at hwN
  have hw10 : w + 1 ≤ 10 := by omega
  have hall_1 := hall (a1, b1) (by simp [pairsAtZero, pairsAdj])
  have hall_2 := hall (a2, b2) (by simp [pairsAtZero, pairsAdj])
  have hall_3 := hall (a3, b3) (by simp [pairsAtZero, pairsAdj])
  have hall_4 := hall (a4, b4) (by simp [pairsAtZero, pairsAdj])
  have hall_5 := hall (a5, b5) (by simp [pairsAtZero, pairsAdj])
  have hneq : ∀ u v, samePair u v m (w + 1) = true → samePair u v (m + 1) w = true → False := by
    intro u v h1 h2
    simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  simp only [pairsAtZero, pairsAdj, List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
  simp only [hasXRot5, Bool.or_eq_false_iff] at h
  rcases hmem1 with rfl | rfl | rfl | rfl | rfl
  · have h2 : samePair a2 b2 (m + 1) w = true ∨ samePair a3 b3 (m + 1) w = true ∨
        samePair a4 b4 (m + 1) w = true ∨ samePair a5 b5 (m + 1) w = true := by
      rcases hmem2 with h2' | rfl | rfl | rfl | rfl
      · rw [h2'] at hsp2; exact False.elim (hneq _ _ hsp1 hsp2)
      · exact Or.inl hsp2
      · exact Or.inr (Or.inl hsp2)
      · exact Or.inr (Or.inr (Or.inl hsp2))
      · exact Or.inr (Or.inr (Or.inr hsp2))
    exact absurd (tryEdgeAt0_of_hit hmw hw10 hsp1 h2 hall_2 hall_3 hall_4 hall_5) (by simp [h.1.1.1.1])
  · have h2 : samePair a1 b1 (m + 1) w = true ∨ samePair a3 b3 (m + 1) w = true ∨
        samePair a4 b4 (m + 1) w = true ∨ samePair a5 b5 (m + 1) w = true := by
      rcases hmem2 with rfl | h2' | rfl | rfl | rfl
      · exact Or.inl hsp2
      · rw [h2'] at hsp2; exact False.elim (hneq _ _ hsp1 hsp2)
      · exact Or.inr (Or.inl hsp2)
      · exact Or.inr (Or.inr (Or.inl hsp2))
      · exact Or.inr (Or.inr (Or.inr hsp2))
    exact absurd (tryEdgeAt0_of_hit hmw hw10 hsp1 h2 hall_1 hall_3 hall_4 hall_5) (by simp [h.1.1.1.2])
  · have h2 : samePair a1 b1 (m + 1) w = true ∨ samePair a2 b2 (m + 1) w = true ∨
        samePair a4 b4 (m + 1) w = true ∨ samePair a5 b5 (m + 1) w = true := by
      rcases hmem2 with rfl | rfl | h2' | rfl | rfl
      · exact Or.inl hsp2
      · exact Or.inr (Or.inl hsp2)
      · rw [h2'] at hsp2; exact False.elim (hneq _ _ hsp1 hsp2)
      · exact Or.inr (Or.inr (Or.inl hsp2))
      · exact Or.inr (Or.inr (Or.inr hsp2))
    exact absurd (tryEdgeAt0_of_hit hmw hw10 hsp1 h2 hall_1 hall_2 hall_4 hall_5) (by simp [h.1.1.2])
  · have h2 : samePair a1 b1 (m + 1) w = true ∨ samePair a2 b2 (m + 1) w = true ∨
        samePair a3 b3 (m + 1) w = true ∨ samePair a5 b5 (m + 1) w = true := by
      rcases hmem2 with rfl | rfl | rfl | h2' | rfl
      · exact Or.inl hsp2
      · exact Or.inr (Or.inl hsp2)
      · exact Or.inr (Or.inr (Or.inl hsp2))
      · rw [h2'] at hsp2; exact False.elim (hneq _ _ hsp1 hsp2)
      · exact Or.inr (Or.inr (Or.inr hsp2))
    exact absurd (tryEdgeAt0_of_hit hmw hw10 hsp1 h2 hall_1 hall_2 hall_3 hall_5) (by simp [h.1.2])
  · have h2 : samePair a1 b1 (m + 1) w = true ∨ samePair a2 b2 (m + 1) w = true ∨
        samePair a3 b3 (m + 1) w = true ∨ samePair a4 b4 (m + 1) w = true := by
      rcases hmem2 with rfl | rfl | rfl | rfl | h2'
      · exact Or.inl hsp2
      · exact Or.inr (Or.inl hsp2)
      · exact Or.inr (Or.inr (Or.inl hsp2))
      · exact Or.inr (Or.inr (Or.inr hsp2))
      · rw [h2'] at hsp2; exact False.elim (hneq _ _ hsp1 hsp2)
    exact absurd (tryEdgeAt0_of_hit hmw hw10 hsp1 h2 hall_1 hall_2 hall_3 hall_4) (by simp [h.2])

theorem list_eq_11 (L : Word) (h : L.length = 11) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, L = [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] := by
  rcases L with _ | ⟨x0, L⟩; simp at h
  rcases L with _ | ⟨x1, L⟩; simp at h
  rcases L with _ | ⟨x2, L⟩; simp at h
  rcases L with _ | ⟨x3, L⟩; simp at h
  rcases L with _ | ⟨x4, L⟩; simp at h
  rcases L with _ | ⟨x5, L⟩; simp at h
  rcases L with _ | ⟨x6, L⟩; simp at h
  rcases L with _ | ⟨x7, L⟩; simp at h
  rcases L with _ | ⟨x8, L⟩; simp at h
  rcases L with _ | ⟨x9, L⟩; simp at h
  rcases L with _ | ⟨x10, L⟩; simp at h
  rcases L with _ | ⟨_, _⟩
  · exact ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,rfl⟩
  · simp at h

theorem list_eq_9 (L : Word) (h : L.length = 9) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8, L = [x0,x1,x2,x3,x4,x5,x6,x7,x8] := by
  rcases L with _ | ⟨x0, L⟩; simp at h
  rcases L with _ | ⟨x1, L⟩; simp at h
  rcases L with _ | ⟨x2, L⟩; simp at h
  rcases L with _ | ⟨x3, L⟩; simp at h
  rcases L with _ | ⟨x4, L⟩; simp at h
  rcases L with _ | ⟨x5, L⟩; simp at h
  rcases L with _ | ⟨x6, L⟩; simp at h
  rcases L with _ | ⟨x7, L⟩; simp at h
  rcases L with _ | ⟨x8, L⟩; simp at h
  rcases L with _ | ⟨_, _⟩
  · exact ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,rfl⟩
  · simp at h

theorem hasXAnyRot11Ultra_sound {yr : Word} (hlen : yr.length = 11)
    (h : hasXAnyRot11Ultra yr = false) (k : Nat) :
    ¬ ∃ q, XMoveAtZero (rotPos k yr) q := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,rfl⟩ := list_eq_11 yr hlen
  simp only [hasXAnyRot11Ultra, Bool.or_eq_false_iff] at h
  rw [← rotPos_mod]
  have hk : k % 11 < 11 := Nat.mod_lt k (by omega)
  match hkval : k % 11 with
  | 0 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1
  | 1 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.2
  | 2 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.1.1.1.1.1.1.2
  | 3 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.1.1.1.1.1.2
  | 4 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.1.1.1.1.2
  | 5 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.1.1.1.2
  | 6 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.1.1.2
  | 7 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.1.2
  | 8 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.1.2
  | 9 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.1.2
  | 10 => exact hasXRot5_sound _ _ _ _ _ _ _ _ _ _ _ h.2
  | n + 11 => omega

theorem canon9_cyclicEq (v : Word) (hv : v.length = 9) : CyclicEq v (canon9 v) := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,rfl⟩ := list_eq_9 v hv
  unfold canon9
  dsimp only
  cases Nat.beq x0 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases Nat.beq x1 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq x2 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases Nat.beq x3 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases Nat.beq x4 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases Nat.beq x5 0
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases Nat.beq x6 0
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases Nat.beq x7 0
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨8, rfl⟩
                · simp only [↓reduceIte]; exact ⟨7, rfl⟩
              · simp only [↓reduceIte]; exact ⟨6, rfl⟩
            · simp only [↓reduceIte]; exact ⟨5, rfl⟩
          · simp only [↓reduceIte]; exact ⟨4, rfl⟩
        · simp only [↓reduceIte]; exact ⟨3, rfl⟩
      · simp only [↓reduceIte]; exact ⟨2, rfl⟩
    · simp only [↓reduceIte]; exact ⟨1, rfl⟩
  · simp only [↓reduceIte]; exact ⟨0, rfl⟩

theorem list_beq_eq {a b : List Nat} : List.beq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [List.beq]
  | cons x xs ih =>
    cases b with
    | nil => simp [List.beq]
    | cons y ys =>
      simp only [List.beq, Bool.and_eq_true, beq_iff_eq]
      rw [ih]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; injection h with h1 h2; exact ⟨h1, h2⟩

theorem checkTMinusRot_sound {a b : Nat} {rest v : Word}
    (hrest : rest.length = 9)
    (hc : checkTMinusRot a b rest = true)
    (htm : TMinusAtHead (a :: b :: rest) v) : Inv0 v := by
  rcases htm with ⟨a', b', rest', heq, hab, rfl⟩
  cases heq
  unfold checkTMinusRot at hc
  have hcond : (Nat.beq (a + 1) b || Nat.beq (b + 1) a) = true := by
    simp only [Bool.or_eq_true, Nat.beq_eq]
    exact hab
  rw [hcond] at hc
  simp only [↓reduceIte, memWordFast, List.any_eq_true, list_beq_eq] at hc
  rcases hc with ⟨u, huG, heq_canon⟩
  have hm_eq : (if Nat.ble a b then a else b) = min a b := by
    by_cases hle : a ≤ b
    · have : Nat.ble a b = true := Nat.ble_eq.mpr hle
      simp [this]; omega
    · have : Nat.ble a b = false := by
        cases hb : Nat.ble a b
        · rfl
        · have := Nat.ble_eq.mp hb; omega
      simp [this]; omega
  have hmap_eq : rest.map (fun x => if Nat.ble (if Nat.ble a b then a else b) x then x - 2 else x) =
      rest.map (fun x => if x < min a b then x else x - 2) := by
    rw [hm_eq]
    apply List.map_congr_left
    intro x _
    by_cases hx : x < min a b
    · have : Nat.ble (min a b) x = false := by
        cases hb : Nat.ble (min a b) x
        · rfl
        · have := Nat.ble_eq.mp hb; omega
      simp [this, hx]
    · have : Nat.ble (min a b) x = true := Nat.ble_eq.mpr (by omega)
      simp [this, hx]
  rw [hmap_eq] at heq_canon
  have hlen_v : (rest.map (fun x => if x < min a b then x else x - 2)).length = 9 := by
    simpa using hrest
  refine ⟨u, huG, ?_⟩
  rw [← heq_canon]
  exact canon9_cyclicEq _ hlen_v

theorem checkAllTMinus11_sound {yr : Word} (hlen : yr.length = 11)
    (h : checkAllTMinus11 yr = true) (k : Nat) {v : Word}
    (htm : TMinusAtHead (rotPos k yr) v) : Inv0 v := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,rfl⟩ := list_eq_11 yr hlen
  simp only [checkAllTMinus11, Bool.and_eq_true] at h
  rw [← rotPos_mod] at htm
  simp only [List.length_cons, List.length_nil] at htm
  have hk : k % 11 < 11 := Nat.mod_lt k (by omega)
  match hkval : k % 11 with
  | 0 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.1.1.1.1.1.1.1.1 htm
  | 1 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.1.1.1.1.1.1.1.2 htm
  | 2 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.1.1.1.1.1.1.2 htm
  | 3 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.1.1.1.1.1.2 htm
  | 4 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.1.1.1.1.2 htm
  | 5 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.1.1.1.2 htm
  | 6 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.1.1.2 htm
  | 7 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.1.2 htm
  | 8 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.1.2 htm
  | 9 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.1.2 htm
  | 10 => rw [hkval] at htm; exact checkTMinusRot_sound (by simp) h.2 htm
  | n + 11 => omega

-- ---------- Main 1-Step Super-Rigidity Theorem for gamma ----------

theorem gammaUM18_y_props {um : Word × Nat} (hum : um ∈ gammaUM18) {j : Nat} (hj : j < 9) (rev : Bool) :
    (tPlusAt um.1 j um.2 rev).length = 11 ∧ ∀ x ∈ tPlusAt um.1 j um.2 rev, x < 11 := by
  have hp := List.all_eq_true.mp gammaUM18_props um hum
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨hu9, _⟩, hult9⟩ := hp
  constructor
  · rw [tPlusAt_length _ _ _ _ (by omega), hu9]
  · intro x hx
    unfold tPlusAt at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · have hmem := List.mem_of_mem_take hx
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, rfl⟩
      have hy9 := hult9 y hy
      unfold gShift; split <;> omega
    · cases rev <;> simp at hx <;> omega
    · have hmem := List.mem_of_mem_drop hx
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, rfl⟩
      have hy9 := hult9 y hy
      unfold gShift; split <;> omega

theorem tPlusAt_g0R_reduces (r0 m : Nat) (hr0 : r0 < 9) (hm : m ≤ 9) (j : Nat) (rev : Bool) :
    ∃ um ∈ gammaUM18, ∃ r < 11,
      tPlusAt (g0R r0) j m rev = (tPlusAt um.1 j um.2 rev).map (fun x => (x + r) % 11) := by
  have hstep : ∀ d, d ≤ r0 → d ≤ m →
      tPlusAt (g0R r0) j m rev = (tPlusAt (g0R (r0 - d)) j (m - d) rev).map (fun x => (x + d) % 11) := by
    intro d
    induction d with
    | zero =>
      intro _ _
      simp only [Nat.sub_zero, Nat.add_zero]
      symm
      have hcongr : (tPlusAt (g0R r0) j m rev).map (fun x => x % 11) =
          (tPlusAt (g0R r0) j m rev).map id := by
        apply List.map_congr_left
        intro x hx
        have hult : ∀ y ∈ g0R r0, y < 9 := by
          intro y hy; unfold g0R at hy; rw [List.mem_map] at hy
          rcases hy with ⟨z, _, rfl⟩; exact Nat.mod_lt _ (by omega)
        have hx11 : x < 11 := by
          unfold tPlusAt at hx; simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · have hmem := List.mem_of_mem_take hx
            rw [List.mem_map] at hmem
            rcases hmem with ⟨y, hy, rfl⟩
            have hy9 := hult y hy
            unfold gShift; split <;> omega
          · cases rev <;> simp at hx <;> omega
          · have hmem := List.mem_of_mem_drop hx
            rw [List.mem_map] at hmem
            rcases hmem with ⟨y, hy, rfl⟩
            have hy9 := hult y hy
            unfold gShift; split <;> omega
        exact Nat.mod_eq_of_lt hx11
      rw [hcongr, List.map_id]
    | succ d ih =>
      intro hdr hdm
      rw [ih (by omega) (by omega)]
      have hgr : g0R (r0 - d) = (g0R (r0 - (d + 1))).map (fun x => (x + 1) % 9) := by
        unfold g0R
        rw [List.map_map]
        apply List.map_congr_left
        intro x _
        dsimp [Function.comp]
        have heq : x + (r0 - d) = (x + (r0 - (d + 1))) + 1 := by omega
        rw [heq, Nat.add_mod (x + (r0 - (d + 1))) 1 9]
      have hult : ∀ y ∈ g0R (r0 - (d + 1)), y < 9 := by
        intro y hy
        unfold g0R at hy; rw [List.mem_map] at hy
        rcases hy with ⟨z, _, rfl⟩
        exact Nat.mod_lt _ (by omega)
      rw [hgr, tPlusAt_rotHeight _ hult j (m - d) ⟨by omega, by omega⟩ rev, List.map_map]
      have hsub : m - d - 1 = m - (d + 1) := by omega
      rw [hsub]
      apply List.map_congr_left
      intro x _
      dsimp [Function.comp]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
  by_cases hle : r0 ≤ m
  · refine ⟨(g0Word, m - r0), ?_, r0, by omega, ?_⟩
    · have hm0 : m - r0 ≤ 9 := by omega
      match m - r0, hm0 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [gammaUM18]
      | n + 10, h => omega
    · have h0 := hstep r0 (Nat.le_refl _) hle
      simp only [Nat.sub_self] at h0
      have hg0 : g0R 0 = g0Word := by decide
      rw [hg0] at h0
      exact h0
  · refine ⟨(g0R (r0 - m), 0), ?_, m, by omega, ?_⟩
    · have hd0 : 1 ≤ r0 - m ∧ r0 - m < 9 := ⟨by omega, by omega⟩
      match r0 - m, hd0 with
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [gammaUM18]
      | 0, h => omega
      | n + 9, h => omega
    · have h0 := hstep m (by omega) (Nat.le_refl _)
      simp only [Nat.sub_self] at h0
      exact h0

theorem nodup_map_lt11 (L : List Nat) (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < 11)
    (f : Nat → Nat) (hinj : ∀ x y, x < 11 → y < 11 → f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx => hlt x (by simp [hx]))⟩
    rw [List.mem_map]
    rintro ⟨b, hb, hfab⟩
    have ha11 := hlt a (by simp)
    have hb11 := hlt b (by simp [hb])
    have heq := hinj b a hb11 ha11 hfab
    subst heq
    exact hnd.1 hb

theorem nodup_reverse_of_nodup (L : List Nat) (h : L.Nodup) : L.reverse.Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih h.2, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hxy hy
    exact h.1 (List.mem_reverse.mp hx)

theorem rotPos_nodup (k : Nat) (L : List Nat) (hnd : L.Nodup) : (rotPos k L).Nodup := by
  unfold rotPos
  split
  · exact List.nodup_nil
  · have htd : (L.take (k % L.length) ++ L.drop (k % L.length)).Nodup := by
      rwa [List.take_append_drop]
    rw [List.nodup_append] at htd ⊢
    refine ⟨htd.2.1, htd.1, ?_⟩
    intro a ha b hb hab
    exact htd.2.2 b hb a ha hab.symm

theorem gamma_super_rigid_locks : ∀ q : Word, q.length < 9 → ¬ ReachableBounded 11 g0Word q := by
  intro q hqlen hreach
  have hclosed : ∀ w v, InvGamma w → v.length ≤ 11 → StepM w v → InvGamma v := by
    intro w v hw hvlen hstep
    rcases hw with ⟨u, huG, hwu⟩ | ⟨um, hum, j, hj, rev, r, hr, flip, hwu⟩
    · have hulen : u.length = 9 := (List.all_eq_true.mp orbitGamma_len u huG |> beq_iff_eq.mp)
      cases hstep with
      | cyclic hc =>
        exact Or.inl ⟨u, huG, cyclicEq_trans (cyclicEq_symm hc) hwu⟩
      | rot =>
        rcases cyclicEq_symm hwu with ⟨k, rfl⟩
        have hrotH := List.all_eq_true.mp orbitGamma_rotH u huG
        simp only [List.any_eq_true] at hrotH
        obtain ⟨v0, hv0G, hv0eq⟩ := hrotH
        have hc0 := (cyclicEqB_true_iff _ _).mp hv0eq
        rw [rotHeight_rotPos]
        exact Or.inl ⟨v0, hv0G, cyclicEq_trans (cyclicEq_symm ⟨k, rfl⟩) hc0⟩
      | sym =>
        rcases cyclicEq_symm hwu with ⟨k, rfl⟩
        have hsym := List.all_eq_true.mp orbitGamma_sym u huG
        simp only [List.any_eq_true] at hsym
        obtain ⟨v0, hv0G, hv0eq⟩ := hsym
        have hc0 := (cyclicEqB_true_iff _ _).mp hv0eq
        exact Or.inl ⟨v0, hv0G, cyclicEq_trans (symWord_rotPos k u) hc0⟩
      | tPlus ht =>
        rcases ht with ⟨j0, m0, rev0, hj0, hm0, rfl⟩
        rw [cyclicEq_length hwu, hulen] at hj0 hm0
        rcases cyclicEq_symm hwu with ⟨k0, rfl⟩
        obtain ⟨j1, hj1, hceq1⟩ := tPlusAt_rotPos_cyclicEq u hulen k0 j0 m0 hj0 rev0
        have hin := List.all_eq_true.mp orbitGamma_in_g0R u huG
        simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true] at hin
        obtain ⟨r0, hr0, hcase⟩ := hin
        have hg0_len : (g0R r0).length = 9 := by simp [g0R, g0Word]
        have hg0_lt9 : ∀ x ∈ g0R r0, x < 9 := by
          intro x hx; unfold g0R at hx; rw [List.mem_map] at hx
          rcases hx with ⟨y, _, rfl⟩; exact Nat.mod_lt _ (by omega)
        rcases hcase with hc_g | hc_sg
        · have hcu : CyclicEq u (g0R r0) := (cyclicEqB_true_iff _ _).mp hc_g
          rcases cyclicEq_symm hcu with ⟨k1, hku⟩
          obtain ⟨j2, hj2, hceq2⟩ := tPlusAt_rotPos_cyclicEq (g0R r0) hg0_len k1 j1 m0 (by omega) rev0
          obtain ⟨um', hum', r', hr', heq_y⟩ := tPlusAt_g0R_reduces r0 m0 hr0 hm0 j2 rev0
          refine Or.inr ⟨um', hum', j2, hj2, rev0, r', hr', false, ?_⟩
          rw [← hku] at hceq1 ⊢
          have hfin := cyclicEq_trans hceq1 hceq2
          simpa [gen18, heq_y] using hfin
        · have hcu : CyclicEq u (symWord (g0R r0)) := (cyclicEqB_true_iff _ _).mp hc_sg
          rcases cyclicEq_symm hcu with ⟨k1, hku⟩
          have hsym_len : (symWord (g0R r0)).length = 9 := by simpa [symWord_length] using hg0_len
          obtain ⟨j2, hj2, hceq2⟩ := tPlusAt_rotPos_cyclicEq (symWord (g0R r0)) hsym_len k1 j1 m0 (by omega) rev0
          rw [symWord_tPlusAt (g0R r0) hg0_len hg0_lt9 j2 m0 (by omega) hm0 rev0] at hceq2
          obtain ⟨j3, hj3lt, hceq3⟩ := tPlusAt_rotPos_cyclicEq (g0R r0) hg0_len 0 (9 - j2) (9 - m0) (by omega) rev0
          rw [rotPos_zero] at hceq3
          obtain ⟨um', hum', r', hr', heq_y⟩ := tPlusAt_g0R_reduces r0 (9 - m0) hr0 (by omega) j3 rev0
          rcases hceq3 with ⟨k3, hk3⟩
          have hsym_rot := symWord_rotPos k3 (tPlusAt (g0R r0) (9 - j2) (9 - m0) rev0)
          rw [hk3] at hsym_rot
          rw [← hku] at hceq1 ⊢
          have hfin := cyclicEq_trans hceq1 (cyclicEq_trans hceq2 (cyclicEq_symm hsym_rot))
          refine Or.inr ⟨um', hum', j3, hj3lt, rev0, r', hr', true, ?_⟩
          simpa [gen18, heq_y] using hfin
      | tMinus htm =>
        rcases cyclicEq_symm hwu with ⟨k, rfl⟩
        have hkm : k % 9 < 9 := Nat.mod_lt k (by omega)
        have hno := List.all_eq_true.mp (List.all_eq_true.mp orbitGamma_noTm u huG) (k % 9) (List.mem_range.mpr hkm)
        simp only [Bool.not_eq_true'] at hno
        rw [← hulen, rotPos_mod] at hno
        exact False.elim ((not_TMinusAtHead_of_false hno) ⟨v, htm⟩)
      | xMove hx =>
        rcases cyclicEq_symm hwu with ⟨k, rfl⟩
        have hkm : k % 9 < 9 := Nat.mod_lt k (by omega)
        have hno := List.all_eq_true.mp (List.all_eq_true.mp orbitGamma_noX u huG) (k % 9) (List.mem_range.mpr hkm)
        simp only [Bool.not_eq_true'] at hno
        rw [← hulen, rotPos_mod] at hno
        exact False.elim ((not_XMoveAtZero_of_false hno) ⟨v, hx⟩)
    · let y0 := tPlusAt um.1 j um.2 rev
      obtain ⟨hy0_len, hy0_lt⟩ := gammaUM18_y_props hum hj rev
      let yr := y0.map (fun x => (x + r) % 11)
      have hyr_len : yr.length = 11 := by simpa [yr, List.length_map] using hy0_len
      have hyr_lt : ∀ x ∈ yr, x < 11 := by
        intro x hx; unfold yr at hx; rw [List.mem_map] at hx
        rcases hx with ⟨z, _, rfl⟩; exact Nat.mod_lt _ (by omega)
      have hgen_len : (gen18 um j rev r flip).length = 11 := by
        cases flip <;> simp [gen18, symWord_length, hy0_len]
      cases hstep with
      | cyclic hc =>
        exact Or.inr ⟨um, hum, j, hj, rev, r, hr, flip, cyclicEq_trans (cyclicEq_symm hc) hwu⟩
      | rot =>
        rcases cyclicEq_symm hwu with ⟨k, rfl⟩
        cases flip
        · have hrot := rotHeight_map_addMod11 y0 hy0_len r
          rw [rotHeight_rotPos]
          refine Or.inr ⟨um, hum, j, hj, rev, (r + 1) % 11, Nat.mod_lt _ (by omega), false, ?_⟩
          simp only [gen18, Bool.false_eq_true, ↓reduceIte]
          change CyclicEq (rotPos k (rotHeight (List.map (fun x => (x + r) % 11) y0))) _
          rw [hrot]
          exact cyclicEq_symm ⟨k, rfl⟩
        · have hrot := symWord_map_addMod11 y0 hy0_len r
          rw [rotHeight_rotPos]
          refine Or.inr ⟨um, hum, j, hj, rev, (r + 10) % 11, Nat.mod_lt _ (by omega), true, ?_⟩
          simp only [gen18, ↓reduceIte]
          change CyclicEq (rotPos k (rotHeight (symWord (List.map (fun x => (x + r) % 11) y0)))) _
          rw [hrot]
          exact cyclicEq_symm ⟨k, rfl⟩
      | sym =>
        rcases cyclicEq_symm hwu with ⟨k, rfl⟩
        cases flip
        · refine Or.inr ⟨um, hum, j, hj, rev, r, hr, true, ?_⟩
          simpa [gen18] using symWord_rotPos k yr
        · refine Or.inr ⟨um, hum, j, hj, rev, r, hr, false, ?_⟩
          have hs := symWord_rotPos k (symWord yr)
          rw [symWord_symWord yr (by simpa [hyr_len] using hyr_lt)] at hs
          simpa [gen18] using hs
      | tPlus ht =>
        rcases ht with ⟨j', m', rev', hj', _, rfl⟩
        rw [tPlusAt_length _ j' m' rev' hj', cyclicEq_length hwu, hgen_len] at hvlen
        omega
      | tMinus htm =>
        rcases cyclicEq_symm hwu with ⟨k, rfl⟩
        have htm_check := gamma_all_18_TMinus_ok
        unfold checkAll18TMinus at htm_check
        simp only [List.all_eq_true, Prod.forall] at htm_check
        have h1 := htm_check um.1 um.2 hum j (by
          match j, hj with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp
          | n + 9, h => omega) rev (by cases rev <;> simp) r (by
          match r, hr with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => simp
          | n + 11, h => omega)
        rw [tPlusFast_eq_tPlusAt] at h1
        cases flip
        · exact Or.inl (checkAllTMinus11_sound hyr_len h1 k (by simpa [gen18] using htm))
        · simp only [gen18, ↓reduceIte] at htm
          have hrk_len : (rotPos k (symWord yr)).length = 11 := by simp [rotPos_length, symWord_length, hyr_len]
          have hrk_lt : ∀ x ∈ rotPos k (symWord yr), x < 11 := by
            intro x hx; rw [rotPos_eq_drop_append_take _ _ (by simp [symWord_length, hyr_len])] at hx
            simp only [List.mem_append] at hx
            rcases hx with hx | hx
            · have := List.mem_of_mem_drop hx
              simp only [symWord, List.mem_map, hyr_len] at this
              rcases this with ⟨z, _, rfl⟩; omega
            · have := List.mem_of_mem_take hx
              simp only [symWord, List.mem_map, hyr_len] at this
              rcases this with ⟨z, _, rfl⟩; omega
          have hy0_nd : y0.Nodup := by
            have hnd := List.all_eq_true.mp gammaUM18_nodup um hum
            simp only [List.all_eq_true, decide_eq_true_eq] at hnd
            have hjnd := hnd j (by
              match j, hj with
              | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp
              | n + 9, h => omega) rev (by cases rev <;> simp)
            rwa [tPlusFast_eq_tPlusAt] at hjnd
          have hyr_nd : yr.Nodup := by
            apply nodup_map_lt11 y0 hy0_nd hy0_lt
            intro x y hx11 hy11 hxy
            by_cases hx : x + r < 11 <;> by_cases hy : y + r < 11
            · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy; omega
            · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy] at hxy; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega
          have hsymyr_nd : (symWord yr).Nodup := by
            unfold symWord
            rw [hyr_len]
            apply nodup_map_lt11 yr.reverse (nodup_reverse_of_nodup yr hyr_nd)
            · exact fun z hz => hyr_lt z (List.mem_reverse.mp hz)
            · intro x y hx11 hy11 hxy
              omega
          have hrk_nd : (rotPos k (symWord yr)).Nodup := rotPos_nodup k (symWord yr) hsymyr_nd
          have htm_s := symWord_TMinus hrk_len hrk_lt hrk_nd htm
          have hceq_s : CyclicEq (rotPos 9 (symWord (rotPos k (symWord yr)))) yr := by
            refine cyclicEq_trans (cyclicEq_symm ⟨9, rfl⟩) ?_
            have hs := symWord_rotPos k (symWord yr)
            rw [symWord_symWord yr (by simpa [hyr_len] using hyr_lt)] at hs
            exact hs
          rcases cyclicEq_symm hceq_s with ⟨k', hk'⟩
          rw [← hk'] at htm_s
          have hinv_symv : Inv0 (symWord v) := checkAllTMinus11_sound hyr_len h1 k' htm_s
          rcases hinv_symv with ⟨u0, hu0G, hv_u0⟩
          have hsym_u0 := List.all_eq_true.mp orbitGamma_sym u0 hu0G
          simp only [List.any_eq_true] at hsym_u0
          obtain ⟨u1, hu1G, hu1eq⟩ := hsym_u0
          have hc1 : CyclicEq (symWord u0) u1 := (cyclicEqB_true_iff _ _).mp hu1eq
          have hv_len : v.length = 9 := by
            have := tMinusAtHead_length htm
            rw [hrk_len] at this; omega
          have hv_lt9 : ∀ x ∈ v, x < 9 := by
            rcases htm with ⟨a, b, rest, heq_p, hab, rfl⟩
            rw [heq_p] at hrk_nd hrk_lt
            simp only [List.nodup_cons] at hrk_nd
            intro z hz
            rw [List.mem_map] at hz
            rcases hz with ⟨x, hx, rfl⟩
            have hx11 : x < 11 := hrk_lt x (by simp [hx])
            have ha11 : a < 11 := hrk_lt a (by simp)
            have hb11 : b < 11 := hrk_lt b (by simp)
            have hne_a : x ≠ a := fun h => hrk_nd.1 (by subst h; simp [hx])
            have hne_b : x ≠ b := fun h => hrk_nd.2.1 (by subst h; exact hx)
            by_cases hxmin : x < min a b
            · simp [hxmin]; omega
            · simp [hxmin]; omega
          have hsym_v : symWord (symWord v) = v := symWord_symWord v (by simpa [hv_len] using hv_lt9)
          rcases hv_u0 with ⟨kv, hkv⟩
          have hsym_ceq : CyclicEq v (symWord u0) := by
            have hs := symWord_rotPos kv (symWord v)
            rw [hsym_v, hkv] at hs
            exact cyclicEq_symm hs
          exact Or.inl ⟨u1, hu1G, cyclicEq_trans hsym_ceq hc1⟩
      | xMove hx =>
        rcases cyclicEq_symm hwu with ⟨k, rfl⟩
        have hx_check := gamma_all_18_X_ok
        unfold checkAll18X at hx_check
        simp only [List.all_eq_true, Prod.forall] at hx_check
        have h1 := hx_check um.1 um.2 hum j (by
          match j, hj with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp
          | n + 9, h => omega) rev (by cases rev <;> simp) r (by
          match r, hr with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => simp
          | n + 11, h => omega)
        simp only [Bool.not_eq_true', tPlusFast_eq_tPlusAt] at h1
        cases flip
        · exact False.elim ((hasXAnyRot11Ultra_sound hyr_len h1 k) ⟨v, by simpa [gen18] using hx⟩)
        · simp only [gen18, ↓reduceIte] at hx
          have hrk_len : (rotPos k (symWord yr)).length = 11 := by simp [rotPos_length, symWord_length, hyr_len]
          have hrk_lt : ∀ x ∈ rotPos k (symWord yr), x < 11 := by
            intro x hx'
            rw [rotPos_eq_drop_append_take _ _ (by simp [symWord_length, hyr_len]), List.mem_append] at hx'
            rcases hx' with hx' | hx'
            · have := List.mem_of_mem_drop hx'
              simp only [symWord, List.mem_map, hyr_len] at this
              rcases this with ⟨z, _, rfl⟩; omega
            · have := List.mem_of_mem_take hx'
              simp only [symWord, List.mem_map, hyr_len] at this
              rcases this with ⟨z, _, rfl⟩; omega
          obtain ⟨q', hxq'⟩ := symWord_XMove hrk_len hrk_lt hx
          have hceq_s : CyclicEq (rotPos 10 (symWord (rotPos k (symWord yr)))) yr := by
            refine cyclicEq_trans (cyclicEq_symm ⟨10, rfl⟩) ?_
            have hs := symWord_rotPos k (symWord yr)
            rw [symWord_symWord yr (by simpa [hyr_len] using hyr_lt)] at hs
            exact hs
          rcases cyclicEq_symm hceq_s with ⟨k', hk'⟩
          rw [← hk'] at hxq'
          exact False.elim ((hasXAnyRot11Ultra_sound hyr_len h1 k') ⟨q', hxq'⟩)
  have hstart : InvGamma g0Word := Or.inl ⟨g0Word, by simp [orbitGamma, g0Word], cyclicEq_refl _⟩
  have hq : InvGamma q := closed_set_unreachable InvGamma hclosed hstart hreach
  rcases hq with ⟨u, huG, hqu⟩ | ⟨um, hum, j, hj, rev, r, hr, flip, hqu⟩
  · have hulen : u.length = 9 := (List.all_eq_true.mp orbitGamma_len u huG |> beq_iff_eq.mp)
    have hql : q.length = 9 := by rw [cyclicEq_length hqu, hulen]
    omega
  · obtain ⟨hy0_len, _⟩ := gammaUM18_y_props hum hj rev
    have hgen_len : (gen18 um j rev r flip).length = 11 := by
      cases flip <;> simp [gen18, symWord_length, List.length_map, hy0_len]
    have hql : q.length = 11 := by rw [cyclicEq_length hqu, hgen_len]
    omega

end HardPetal
