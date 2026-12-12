import HardPetal.Basic
import HardPetal.Moves

namespace HardPetal

/-- Theorem 1.1 (Abstract Invariant Obstruction): Any property closed under bounded M-steps
    cannot exit to a word violating it within the petal bound B. -/
theorem closed_set_unreachable {B : Nat} (Inv : Word → Prop)
    (hclosed : ∀ u v, Inv u → v.length ≤ B → StepM u v → Inv v)
    {p q : Word} (hp : Inv p) (hreach : ReachableBounded B p q) : Inv q := by
  induction hreach with
  | refl _ _ => exact hp
  | step p r _ _ hstep hrest ih =>
    exact ih (hclosed p r hp (ReachableBounded.head_le hrest) hstep)

/-- Theorem 1.1(1) (Finite Rigid Orbit Obstruction, Excess >= 2):
    If a finite list S0 of length-N words is closed under rotPos 1, rotHeight, and symWord,
    and no word in S0 admits TMinusAtHead or XMoveAtZero, then no word in S0 can reach any
    word of length < N without exceeding N petals. -/
theorem rigid_orbit_locks
    (N : Nat) (S0 : List Word)
    (hlen : ∀ u ∈ S0, u.length = N)
    (hrotPos : ∀ u ∈ S0, rotPos 1 u ∈ S0)
    (hrotH : ∀ u ∈ S0, rotHeight u ∈ S0)
    (hsym : ∀ u ∈ S0, symWord u ∈ S0)
    (hnoTm : ∀ u ∈ S0, hasTMinusHeadB u = false)
    (hnoX : ∀ u ∈ S0, hasXMoveAtZeroB u = false)
    {p q : Word} (hp : p ∈ S0) (hq : q.length < N) :
    ¬ ReachableBounded N p q := by
  intro hreach
  have hrotK : ∀ k u, u ∈ S0 → rotPos k u ∈ S0 := by
    intro k
    induction k with
    | zero => intro u hu; simpa [rotPos_zero] using hu
    | succ k ih =>
      intro u hu
      have hk : rotPos (k + 1) u = rotPos 1 (rotPos k u) := by
        rw [rotPos_add, Nat.add_comm]
      rw [hk]
      exact hrotPos _ (ih u hu)
  have hinv : ∀ u v, (u ∈ S0) → v.length ≤ N → StepM u v → v ∈ S0 := by
    intro u v hu hvlen hstep
    cases hstep with
    | cyclic hc =>
      rcases hc with ⟨k, rfl⟩
      exact hrotK k u hu
    | rot => exact hrotH u hu
    | sym => exact hsym u hu
    | tPlus ht =>
      rcases ht with ⟨j, m, rev, hj, _, rfl⟩
      rw [tPlusAt_length u j m rev hj, hlen u hu] at hvlen
      omega
    | tMinus htm =>
      exact False.elim ((not_TMinusAtHead_of_false (hnoTm u hu)) ⟨v, htm⟩)
    | xMove hx =>
      exact False.elim ((not_XMoveAtZero_of_false (hnoX u hu)) ⟨v, hx⟩)
  have hqS0 : q ∈ S0 := closed_set_unreachable (fun w => w ∈ S0) hinv hp hreach
  have hqlen : q.length = N := hlen q hqS0
  omega

/-- Theorem 1.1(2) (1-Step Super-Rigidity Obstruction, Excess >= 4):
    If S0 (length N) and S1 (length N+2) satisfy:
    - S0 is closed under rotPos 1, rotHeight, symWord, with no TMinus and no XMove;
    - S1 is closed under rotPos 1, rotHeight, symWord, with no XMove;
    - every TPlus from S0 lands in S1, and every TMinus from S1 lands in S0;
    then no word in S0 can reach any word of length < N within N+2 petals. -/
theorem super_rigid_locks
    (N : Nat) (S0 S1 : List Word)
    (hlen0 : ∀ u ∈ S0, u.length = N)
    (hlen1 : ∀ u ∈ S1, u.length = N + 2)
    (hrotPos0 : ∀ u ∈ S0, rotPos 1 u ∈ S0)
    (hrotH0 : ∀ u ∈ S0, rotHeight u ∈ S0)
    (hsym0 : ∀ u ∈ S0, symWord u ∈ S0)
    (hrotPos1 : ∀ u ∈ S1, rotPos 1 u ∈ S1)
    (hrotH1 : ∀ u ∈ S1, rotHeight u ∈ S1)
    (hsym1 : ∀ u ∈ S1, symWord u ∈ S1)
    (hnoTm0 : ∀ u ∈ S0, hasTMinusHeadB u = false)
    (hnoX0 : ∀ u ∈ S0, hasXMoveAtZeroB u = false)
    (hnoX1 : ∀ u ∈ S1, hasXMoveAtZeroB u = false)
    (htPlus0 : ∀ u ∈ S0, ∀ v, TPlusStep u v → v ∈ S1)
    (htMinus1 : ∀ u ∈ S1, ∀ v, TMinusAtHead u v → v ∈ S0)
    {p q : Word} (hp : p ∈ S0) (hq : q.length < N) :
    ¬ ReachableBounded (N + 2) p q := by
  intro hreach
  have hrotK0 : ∀ k u, u ∈ S0 → rotPos k u ∈ S0 := by
    intro k
    induction k with
    | zero => intro u hu; simpa [rotPos_zero] using hu
    | succ k ih =>
      intro u hu
      have hk : rotPos (k + 1) u = rotPos 1 (rotPos k u) := by
        rw [rotPos_add, Nat.add_comm]
      rw [hk]
      exact hrotPos0 _ (ih u hu)
  have hrotK1 : ∀ k u, u ∈ S1 → rotPos k u ∈ S1 := by
    intro k
    induction k with
    | zero => intro u hu; simpa [rotPos_zero] using hu
    | succ k ih =>
      intro u hu
      have hk : rotPos (k + 1) u = rotPos 1 (rotPos k u) := by
        rw [rotPos_add, Nat.add_comm]
      rw [hk]
      exact hrotPos1 _ (ih u hu)
  have hinv : ∀ u v, (u ∈ S0 ∨ u ∈ S1) → v.length ≤ N + 2 → StepM u v → (v ∈ S0 ∨ v ∈ S1) := by
    intro u v hu hvlen hstep
    rcases hu with hu0 | hu1
    · cases hstep with
      | cyclic hc => rcases hc with ⟨k, rfl⟩; exact Or.inl (hrotK0 k u hu0)
      | rot => exact Or.inl (hrotH0 u hu0)
      | sym => exact Or.inl (hsym0 u hu0)
      | tPlus ht => exact Or.inr (htPlus0 u hu0 v ht)
      | tMinus htm => exact False.elim ((not_TMinusAtHead_of_false (hnoTm0 u hu0)) ⟨v, htm⟩)
      | xMove hx => exact False.elim ((not_XMoveAtZero_of_false (hnoX0 u hu0)) ⟨v, hx⟩)
    · cases hstep with
      | cyclic hc => rcases hc with ⟨k, rfl⟩; exact Or.inr (hrotK1 k u hu1)
      | rot => exact Or.inr (hrotH1 u hu1)
      | sym => exact Or.inr (hsym1 u hu1)
      | tPlus ht =>
        rcases ht with ⟨j, m, rev, hj, _, rfl⟩
        rw [tPlusAt_length u j m rev hj, hlen1 u hu1] at hvlen
        omega
      | tMinus htm => exact Or.inl (htMinus1 u hu1 v htm)
      | xMove hx => exact False.elim ((not_XMoveAtZero_of_false (hnoX1 u hu1)) ⟨v, hx⟩)
  have hqIn : q ∈ S0 ∨ q ∈ S1 :=
    closed_set_unreachable (fun w => w ∈ S0 ∨ w ∈ S1) hinv (Or.inl hp) hreach
  rcases hqIn with h0 | h1
  · have := hlen0 q h0; omega
  · have := hlen1 q h1; omega

/-- Canonical Orbit Obstruction: only checks the 2N canonical words in G0, using
    rotHeight_rotPos and symWord_rotPos to lift CyclicEq invariance automatically. -/
theorem rigid_orbit_locks_canon
    (N : Nat) (hN : N ≥ 1) (G0 : List Word)
    (hlen : G0.all (fun u => u.length == N) = true)
    (hrotH : G0.all (fun u => G0.any (fun v => cyclicEqB (rotHeight u) v)) = true)
    (hsym : G0.all (fun u => G0.any (fun v => cyclicEqB (symWord u) v)) = true)
    (hnoTm : G0.all (fun u => (List.range N).all (fun k => !hasTMinusHeadB (rotPos k u))) = true)
    (hnoX : G0.all (fun u => (List.range N).all (fun k => !hasXMoveAtZeroB (rotPos k u))) = true)
    {p q : Word} (hp : p ∈ G0) (hq : q.length < N) :
    ¬ ReachableBounded N p q := by
  intro hreach
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.mem_range] at hlen hrotH hsym hnoTm hnoX
  let Inv : Word → Prop := fun w => ∃ u ∈ G0, CyclicEq w u
  have hclosed : ∀ u v, Inv u → v.length ≤ N → StepM u v → Inv v := by
    intro w v ⟨u, huG, hwu⟩ hvlen hstep
    have hulen : u.length = N := hlen u huG
    cases hstep with
    | cyclic hc =>
      exact ⟨u, huG, cyclicEq_trans (cyclicEq_symm hc) hwu⟩
    | rot =>
      rcases cyclicEq_symm hwu with ⟨k, rfl⟩
      obtain ⟨v0, hv0G, hv0eq⟩ := hrotH u huG
      have hc0 : CyclicEq (rotHeight u) v0 := (cyclicEqB_true_iff _ _).mp hv0eq
      rw [rotHeight_rotPos]
      exact ⟨v0, hv0G, cyclicEq_trans (cyclicEq_symm ⟨k, rfl⟩) hc0⟩
    | sym =>
      rcases cyclicEq_symm hwu with ⟨k, rfl⟩
      obtain ⟨v0, hv0G, hv0eq⟩ := hsym u huG
      have hc0 : CyclicEq (symWord u) v0 := (cyclicEqB_true_iff _ _).mp hv0eq
      exact ⟨v0, hv0G, cyclicEq_trans (symWord_rotPos k u) hc0⟩
    | tPlus ht =>
      rcases ht with ⟨j, m, rev, hj, _, rfl⟩
      rw [tPlusAt_length w j m rev hj, cyclicEq_length hwu, hulen] at hvlen
      omega
    | tMinus htm =>
      rcases cyclicEq_symm hwu with ⟨k, rfl⟩
      have hpos : 0 < u.length := by omega
      have hkm : k % N < N := Nat.mod_lt k (by omega)
      have hnot : hasTMinusHeadB (rotPos (k % N) u) = false := hnoTm u huG (k % N) hkm
      rw [← hulen, rotPos_mod] at hnot
      exact False.elim ((not_TMinusAtHead_of_false hnot) ⟨v, htm⟩)
    | xMove hx =>
      rcases cyclicEq_symm hwu with ⟨k, rfl⟩
      have hpos : 0 < u.length := by omega
      have hkm : k % N < N := Nat.mod_lt k (by omega)
      have hnot : hasXMoveAtZeroB (rotPos (k % N) u) = false := hnoX u huG (k % N) hkm
      rw [← hulen, rotPos_mod] at hnot
      exact False.elim ((not_XMoveAtZero_of_false hnot) ⟨v, hx⟩)
  obtain ⟨u, huG, hqu⟩ := closed_set_unreachable Inv hclosed ⟨p, hp, cyclicEq_refl p⟩ hreach
  have hqlen : q.length = N := by rw [cyclicEq_length hqu, hlen u huG]
  omega

-- ============================================================================
-- Generalized Theorem 1.1(2): Automatic 1-step super-rigidity for arbitrary odd N >= 5
-- ============================================================================

private theorem rotPos_append_swap_gen (A B : List Nat) (hAB : A.length > 0 ∨ B.length > 0) :
    rotPos A.length (A ++ B) = B ++ A := by
  have hlen : (A ++ B).length = A.length + B.length := List.length_append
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

private theorem rotPos_map_gen (k : Nat) (p : Word) (f : Nat → Nat) :
    (rotPos k p).map f = rotPos k (p.map f) := by
  unfold rotPos
  by_cases hp : p.length = 0
  · have hp0 : p = [] := List.length_eq_zero_iff.mp hp
    subst hp0; simp
  · simp [hp, List.map_append, List.map_drop, List.map_take]

private theorem symWord_symWord_gen (z : Word) (hz : ∀ x ∈ z, x < z.length) :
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

theorem tPlusAt_cyclicEq_zero (u : Word) (j m : Nat) (hj : j ≤ u.length) (rev : Bool) :
    CyclicEq (tPlusAt u j m rev) (tPlusAt (rotPos j u) 0 m rev) := by
  unfold tPlusAt
  rw [rotPos_map_gen]
  let gp := u.map (gShift m)
  let pair := if rev then [m + 1, m] else [m, m + 1]
  have hlen_gp : gp.length = u.length := by simp [gp]
  have htake_len : (gp.take j).length = j := by simp [List.length_take, hlen_gp, hj]
  refine ⟨j, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; simp [rotPos_zero]
  · have hswap := rotPos_append_swap_gen (gp.take j) (pair ++ gp.drop j) (by left; omega)
    rw [htake_len] at hswap
    have hassoc : gp.take j ++ pair ++ gp.drop j = gp.take j ++ (pair ++ gp.drop j) := by
      simp [List.append_assoc]
    rw [hassoc, hswap]
    have hrot : rotPos j gp = gp.drop j ++ gp.take j := by
      unfold rotPos
      have hne : gp.length ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      by_cases hjN : j = gp.length
      · subst hjN; simp
      · have hjlt : j < gp.length := by omega
        rw [Nat.mod_eq_of_lt hjlt]
    rw [hrot]
    simp [pair, List.append_assoc]

theorem tPlusAt_rotPos_cyclicEq_gen (u : Word) (hpos : 0 < u.length) (k j m : Nat)
    (hj : j ≤ u.length) (rev : Bool) :
    ∃ j' < u.length, CyclicEq (tPlusAt (rotPos k u) j m rev) (tPlusAt u j' m rev) := by
  have hc1 := tPlusAt_cyclicEq_zero (rotPos k u) j m (by rw [rotPos_length]; exact hj) rev
  rw [rotPos_add] at hc1
  let s := (j + k) % u.length
  have hs : s < u.length := Nat.mod_lt _ hpos
  have hrot_mod : rotPos (j + k) u = rotPos s u := (rotPos_mod (j + k) u).symm
  rw [hrot_mod] at hc1
  have hc2 := tPlusAt_cyclicEq_zero u s m (Nat.le_of_lt hs) rev
  exact ⟨s, hs, cyclicEq_trans hc1 (cyclicEq_symm hc2)⟩

private theorem add_mod_cancel_right {x y r M : Nat} (hM : 0 < M)
    (hx : x < M) (hy : y < M) (heq : (x + r) % M = (y + r) % M) : x = y := by
  have h1 : (x + r + (M - r % M)) % M = (y + r + (M - r % M)) % M := by
    rw [Nat.add_mod (x + r), heq, ← Nat.add_mod (y + r)]
  have hsimp : ∀ z, z < M → (z + r + (M - r % M)) % M = z := by
    intro z hz
    have hr : r % M < M := Nat.mod_lt r hM
    rw [Nat.add_assoc, Nat.add_mod z (r + (M - r % M)) M]
    have hrm : (r + (M - r % M)) % M = 0 := by
      rw [Nat.add_mod]
      by_cases hr0 : r % M = 0
      · simp [hr0]
      · rw [Nat.mod_eq_of_lt (by omega : M - r % M < M),
            show r % M + (M - r % M) = M by omega, Nat.mod_self]
    rw [hrm, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hz]
  rwa [hsimp x hx, hsimp y hy] at h1

private theorem rotHeight_map_addMod_gen (z : Word) (M r : Nat) (_hM : 0 < M) (hlen : z.length = M) :
    rotHeight (z.map (fun x => (x + r) % M)) = z.map (fun x => (x + (r + 1) % M) % M) := by
  unfold rotHeight
  simp only [List.length_map, hlen, List.map_map]
  apply List.map_congr_left
  intro x _
  dsimp [Function.comp]
  rw [Nat.add_mod ((x + r) % M) 1 M, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod x ((r + 1) % M) M, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem symWord_map_addMod_gen (z : Word) (M r : Nat) (hM : 0 < M) (hlen : z.length = M) :
    rotHeight (symWord (z.map (fun x => (x + r) % M))) =
      symWord (z.map (fun x => (x + (r + (M - 1)) % M) % M)) := by
  unfold rotHeight symWord
  simp only [List.length_map, List.length_reverse, hlen, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  dsimp [Function.comp]
  let a := (x + r) % M
  have ha : a < M := Nat.mod_lt _ hM
  have hmod : (x + (r + (M - 1)) % M) % M = (a + (M - 1)) % M := by
    change (x + (r + (M - 1)) % M) % M = ((x + r) % M + (M - 1)) % M
    rw [Nat.add_mod x ((r + (M - 1)) % M) M, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((x + r) % M) (M - 1) M, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  rw [hmod]
  change (M - 1 - a + 1) % M = M - 1 - (a + (M - 1)) % M
  by_cases ha0 : a = 0
  · rw [ha0]
    have hlt : M - 1 < M := by omega
    rw [Nat.zero_add, Nat.mod_eq_of_lt hlt, show M - 1 - 0 + 1 = M by omega, Nat.mod_self]
    omega
  · have hge : M ≤ a + (M - 1) := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem rotHeight_iter_closed (N : Nat) (hN : 0 < N) {G0 : List Word}
    (hlen : ∀ u ∈ G0, u.length = N)
    (hlt : ∀ u ∈ G0, ∀ x ∈ u, x < N)
    (hrotH : ∀ u ∈ G0, ∃ v ∈ G0, CyclicEq (rotHeight u) v)
    (u : Word) (hu : u ∈ G0) (r : Nat) :
    ∃ v ∈ G0, CyclicEq (u.map (fun x => (x + r) % N)) v := by
  induction r with
  | zero =>
    refine ⟨u, hu, ?_⟩
    have hcongr : u.map (fun x => (x + 0) % N) = u.map id := by
      apply List.map_congr_left
      intro x hx
      simp [Nat.mod_eq_of_lt (hlt u hu x hx)]
    rw [hcongr, List.map_id]
    exact cyclicEq_refl u
  | succ r ih =>
    rcases ih with ⟨v, hvG, hcv⟩
    obtain ⟨w, hwG, hcw⟩ := hrotH v hvG
    have hstep : rotHeight (u.map (fun x => (x + r) % N)) = u.map (fun x => (x + (r + 1)) % N) := by
      rw [rotHeight_map_addMod_gen u N r hN (hlen u hu)]
      apply List.map_congr_left
      intro x _
      rw [Nat.add_mod x ((r + 1) % N) N, Nat.mod_mod, ← Nat.add_mod]
    have hrot_eq : CyclicEq (rotHeight (u.map (fun x => (x + r) % N))) (rotHeight v) := by
      rcases cyclicEq_symm hcv with ⟨k, hk⟩
      rw [← hk, rotHeight_rotPos]
      exact cyclicEq_symm ⟨k, rfl⟩
    rw [hstep] at hrot_eq
    exact ⟨w, hwG, cyclicEq_trans hrot_eq hcw⟩

private theorem symWord_TMinus_gen (M : Nat) (hM : M ≥ 3) {p v : Word}
    (hp : p.length = M) (hlt : ∀ x ∈ p, x < M)
    (hnd : p.Nodup) (htm : TMinusAtHead p v) :
    TMinusAtHead (rotPos (M - 2) (symWord p)) (symWord v) := by
  rcases htm with ⟨a, b, rest, rfl, hab, rfl⟩
  have hrest_len : rest.length = M - 2 := by simp at hp; omega
  have hrestM : ∀ x ∈ rest, x < M := fun x hx => hlt x (by simp [hx])
  have hnd_a : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
  have hnd_b : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hsym : symWord (a :: b :: rest) = rest.reverse.map (fun x => M - 1 - x) ++ [M - 1 - b, M - 1 - a] := by
    unfold symWord
    simp only [hp, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  have hrot : rotPos (M - 2) (symWord (a :: b :: rest)) =
      [M - 1 - b, M - 1 - a] ++ rest.reverse.map (fun x => M - 1 - x) := by
    rw [hsym]
    have hsw := rotPos_append_swap_gen (rest.reverse.map (fun x => M - 1 - x)) [M - 1 - b, M - 1 - a] (by right; simp)
    simpa [hrest_len] using hsw
  rw [hrot]
  refine ⟨M - 1 - b, M - 1 - a, rest.reverse.map (fun x => M - 1 - x), rfl, ?_, ?_⟩
  · have haM : a < M := hlt a (by simp)
    have hbM : b < M := hlt b (by simp)
    rcases hab with h1 | h1
    · left; omega
    · right; omega
  · unfold symWord
    simp only [List.length_map, hrest_len, List.map_reverse, List.map_map]
    refine congrArg List.reverse (List.map_congr_left ?_)
    intro x hx
    have hxM := hrestM x hx
    have haM : a < M := hlt a (by simp)
    have hbM : b < M := hlt b (by simp)
    have hxa : x ≠ a := fun h => hnd_a (List.mem_cons_of_mem b (h ▸ hx))
    have hxb : x ≠ b := fun h => hnd_b (h ▸ hx)
    dsimp [Function.comp]
    by_cases hxmin : x < min a b
    · have hm2 : ¬ (M - 1 - x < min (M - 1 - b) (M - 1 - a)) := by omega
      simp [hxmin, hm2]; omega
    · have hm2 : M - 1 - x < min (M - 1 - b) (M - 1 - a) := by omega
      simp [hxmin, hm2]; omega

private theorem pairsAdj_append_even_gen (A B : List Nat) (hA : A.length % 2 = 0) :
    pairsAdj (A ++ B) = pairsAdj A ++ pairsAdj B := by
  match A with
  | [] => simp [pairsAdj]
  | [_] => simp at hA
  | x :: y :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at hA; omega
    simp only [List.cons_append, pairsAdj]
    rw [pairsAdj_append_even_gen rest B hrest]

private theorem pairsAdj_reverse_map_gen (L : List Nat) (hL : L.length % 2 = 0) (f : Nat → Nat) :
    pairsAdj (L.reverse.map f) = (pairsAdj L).reverse.map (fun uv => (f uv.2, f uv.1)) := by
  match L with
  | [] => simp [pairsAdj]
  | [_] => simp at hL
  | x :: y :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at hL; omega
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, pairsAdj]
    have hlen_rev : (rest.reverse.map f).length % 2 = 0 := by simpa using hrest
    have happ : rest.reverse.map f ++ [f y] ++ [f x] = rest.reverse.map f ++ [f y, f x] := by simp
    rw [happ, pairsAdj_append_even_gen _ [f y, f x] hlen_rev]
    rw [pairsAdj_reverse_map_gen rest hrest f]
    simp [pairsAdj]

private theorem symWord_XMove_gen (M : Nat) (hodd : M % 2 = 1) (hM : M ≥ 5) {p q : Word}
    (hp : p.length = M) (hlt : ∀ x ∈ p, x < M) (hx : XMoveAtZero p q) :
    ∃ q', XMoveAtZero (rotPos (M - 1) (symWord p)) q' := by
  rcases hx with ⟨_, _, m, w, hmw, hwN, ⟨⟨u1, v1⟩, hmem1, hsp1⟩, ⟨⟨u2, v2⟩, hmem2, hsp2⟩, hall, _⟩
  rw [hp] at hwN
  cases p with
  | nil => simp at hp; omega
  | cons a0 rest =>
    have hrest_len : rest.length = M - 1 := by simp at hp; omega
    have hrest_even : rest.length % 2 = 0 := by omega
    have hsym : symWord (a0 :: rest) = rest.reverse.map (fun x => M - 1 - x) ++ [M - 1 - a0] := by
      unfold symWord
      simp only [hp, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    have hrot : rotPos (M - 1) (symWord (a0 :: rest)) =
        (M - 1 - a0) :: rest.reverse.map (fun x => M - 1 - x) := by
      rw [hsym]
      have hsw := rotPos_append_swap_gen (rest.reverse.map (fun x => M - 1 - x)) [M - 1 - a0] (by right; simp)
      simpa [hrest_len] using hsw
    rw [hrot]
    have hu1_M : u1 < M := hlt u1 (mem_pairsAtZero_mem hmem1).1
    have hv1_M : v1 < M := hlt v1 (mem_pairsAtZero_mem hmem1).2
    have hu2_M : u2 < M := hlt u2 (mem_pairsAtZero_mem hmem2).1
    have hv2_M : v2 < M := hlt v2 (mem_pairsAtZero_mem hmem2).2
    let m' := M - 2 - w
    let w' := M - 2 - m
    refine ⟨_, by simp [hrest_len]; omega, by simp [hrest_len]; omega, m', w', by omega, by simp [hrest_len]; omega, ?_, ?_, ?_, rfl⟩
    · refine ⟨(M - 1 - v1, M - 1 - u1), ?_, ?_⟩
      · change (M - 1 - v1, M - 1 - u1) ∈ pairsAdj (rest.reverse.map (fun x => M - 1 - x))
        rw [pairsAdj_reverse_map_gen rest hrest_even (fun x => M - 1 - x), List.mem_map]
        exact ⟨(u1, v1), List.mem_reverse.mpr hmem1, rfl⟩
      · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp1 ⊢
        rcases hsp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; constructor <;> omega
        · right; constructor <;> omega
    · refine ⟨(M - 1 - v2, M - 1 - u2), ?_, ?_⟩
      · change (M - 1 - v2, M - 1 - u2) ∈ pairsAdj (rest.reverse.map (fun x => M - 1 - x))
        rw [pairsAdj_reverse_map_gen rest hrest_even (fun x => M - 1 - x), List.mem_map]
        exact ⟨(u2, v2), List.mem_reverse.mpr hmem2, rfl⟩
      · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp2 ⊢
        rcases hsp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; constructor <;> omega
        · right; constructor <;> omega
    · intro uv huv
      change uv ∈ pairsAdj (rest.reverse.map (fun x => M - 1 - x)) at huv
      rw [pairsAdj_reverse_map_gen rest hrest_even (fun x => M - 1 - x), List.mem_map] at huv
      rcases huv with ⟨⟨u, v⟩, huv_rev, rfl⟩
      have huv_mem : (u, v) ∈ pairsAtZero (a0 :: rest) := List.mem_reverse.mp huv_rev
      have hval := hall (u, v) huv_mem
      have huM : u < M := hlt u (mem_pairsAtZero_mem huv_mem).1
      have hvM : v < M := hlt v (mem_pairsAtZero_mem huv_mem).2
      simp only [validOtherPair, samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hval ⊢
      rcases hval with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | heq)
      · left; left; left; exact ⟨by omega, by omega⟩
      · left; left; right; exact ⟨by omega, by omega⟩
      · left; right; left; exact ⟨by omega, by omega⟩
      · left; right; right; exact ⟨by omega, by omega⟩
      · right
        simp only [decide_eq_true_eq] at heq ⊢
        have hleft : decide (m' + 2 ≤ M - 1 - v ∧ M - 1 - v ≤ w' - 1) = decide (m + 2 ≤ v ∧ v ≤ w - 1) := by
          by_cases hA : m + 2 ≤ v ∧ v ≤ w - 1 <;>
            by_cases hB : m' + 2 ≤ M - 1 - v ∧ M - 1 - v ≤ w' - 1 <;>
            simp [hA, hB] <;> omega
        have hright : decide (m' + 2 ≤ M - 1 - u ∧ M - 1 - u ≤ w' - 1) = decide (m + 2 ≤ u ∧ u ≤ w - 1) := by
          by_cases hA : m + 2 ≤ u ∧ u ≤ w - 1 <;>
            by_cases hB : m' + 2 ≤ M - 1 - u ∧ M - 1 - u ≤ w' - 1 <;>
            simp [hA, hB] <;> omega
        rw [hleft, hright, heq]

def NoModTMinus (p : Word) : Prop :=
  ∀ i (hi : i < p.length),
    let a := p[i]'hi
    let b := p[(i + 1) % p.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ i) hi))
    (a + 1) % p.length ≠ b ∧ (b + 1) % p.length ≠ a

theorem noModTMinus_rotPos {p : Word} (h : NoModTMinus p) (k : Nat) :
    NoModTMinus (rotPos k p) := by
  intro i hi
  have hpos : 0 < p.length := by
    by_cases h0 : p.length = 0
    · rw [rotPos_length, h0] at hi; omega
    · exact Nat.pos_of_ne_zero h0
  have hlen : (rotPos k p).length = p.length := rotPos_length k p
  have hi1 : (i + 1) % (rotPos k p).length < (rotPos k p).length := Nat.mod_lt _ (by rw [hlen]; exact hpos)
  rw [rotPos_getElem hpos k i hi, rotPos_getElem hpos k ((i + 1) % (rotPos k p).length) hi1]
  have heq_idx : ((i + 1) % (rotPos k p).length + k) % p.length = ((i + k) % p.length + 1) % p.length := by
    rw [hlen, Nat.add_mod ((i + 1) % p.length), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((i + k) % p.length) 1 p.length, Nat.mod_mod, ← Nat.add_mod]
    rw [show i + 1 + k = i + k + 1 by omega]
  simp only [hlen]
  have heq_idx' : ((i + 1) % p.length + k) % p.length = ((i + k) % p.length + 1) % p.length := by
    simpa [hlen] using heq_idx
  have h0 := h ((i + k) % p.length) (Nat.mod_lt _ hpos)
  simpa only [heq_idx'] using h0

theorem noModTMinus_of_G0 {N : Nat} (hN : N ≥ 3) {G0 : List Word}
    (hlen : ∀ u ∈ G0, u.length = N)
    (hlt : ∀ u ∈ G0, ∀ x ∈ u, x < N)
    (hrotH : ∀ u ∈ G0, ∃ v ∈ G0, CyclicEq (rotHeight u) v)
    (hnoTm : ∀ u ∈ G0, ∀ k < N, hasTMinusHeadB (rotPos k u) = false)
    {u : Word} (hu : u ∈ G0) : NoModTMinus u := by
  intro i hi
  have hu_len : u.length = N := hlen u hu
  have hiN : i < N := by rw [← hu_len]; exact hi
  have hi1 : (i + 1) % u.length < u.length := Nat.mod_lt _ (by rw [hu_len]; omega)
  let a := u[i]'hi
  let b := u[(i + 1) % u.length]'hi1
  have haN : a < N := hlt u hu a (List.getElem_mem hi)
  have hbN : b < N := hlt u hu b (List.getElem_mem hi1)
  have hcheck : ∀ r < N, ∀ v ∈ G0, CyclicEq (u.map (fun x => (x + r) % N)) v →
      (a + r) % N + 1 ≠ (b + r) % N ∧ (b + r) % N + 1 ≠ (a + r) % N := by
    intro r hr v hv hcv
    rcases cyclicEq_symm hcv with ⟨k, hk⟩
    have hv_len : v.length = N := hlen v hv
    have hkm : (k + i) % N < N := Nat.mod_lt _ (by omega)
    have hnot := not_TMinusAtHead_of_false (hnoTm v hv ((k + i) % N) hkm)
    have hrot_pos : rotPos ((k + i) % N) v = rotPos i (u.map (fun x => (x + r) % N)) := by
      have h1 : rotPos ((k + i) % N) v = rotPos ((k + i) % v.length) v := by rw [hv_len]
      rw [h1, rotPos_mod, Nat.add_comm k i, ← rotPos_add, hk]
    have hlen_ur : (u.map (fun x => (x + r) % N)).length = N := by simp [hu_len]
    have hlen_rot : (rotPos i (u.map (fun x => (x + r) % N))).length = N := by
      rw [rotPos_length, hlen_ur]
    have hge2 : 2 ≤ (rotPos i (u.map (fun x => (x + r) % N))).length := by omega
    obtain ⟨x0, x1, rest, heq_rot⟩ : ∃ x0 x1 rest, rotPos i (u.map (fun x => (x + r) % N)) = x0 :: x1 :: rest := by
      rcases hL : rotPos i (u.map (fun x => (x + r) % N)) with _ | ⟨x0, L1⟩
      · rw [hL] at hge2; simp at hge2
      · rcases L1 with _ | ⟨x1, rest⟩
        · rw [hL] at hge2; simp at hge2
        · exact ⟨x0, x1, rest, rfl⟩
    have hx0 : x0 = (a + r) % N := by
      have hg := rotPos_getElem (by rw [hlen_ur]; omega) i 0 (by rw [hlen_rot]; omega)
      have h0q : (rotPos i (u.map (fun x => (x + r) % N)))[0]? = some x0 := by rw [heq_rot]; rfl
      have h0l : (rotPos i (u.map (fun x => (x + r) % N)))[0]? =
          some ((rotPos i (u.map (fun x => (x + r) % N)))[0]'(by rw [hlen_rot]; omega)) :=
        List.getElem?_eq_getElem (by rw [hlen_rot]; omega)
      rw [h0l, hg] at h0q
      injection h0q with h0eq
      have h0lt : i < (u.map (fun x => (x + r) % N)).length := by rw [hlen_ur]; omega
      simp only [Nat.zero_add, Nat.mod_eq_of_lt h0lt, List.getElem_map] at h0eq
      exact h0eq.symm
    have hx1 : x1 = (b + r) % N := by
      have hg := rotPos_getElem (by rw [hlen_ur]; omega) i 1 (by rw [hlen_rot]; omega)
      have h1q : (rotPos i (u.map (fun x => (x + r) % N)))[1]? = some x1 := by rw [heq_rot]; rfl
      have h1l : (rotPos i (u.map (fun x => (x + r) % N)))[1]? =
          some ((rotPos i (u.map (fun x => (x + r) % N)))[1]'(by rw [hlen_rot]; omega)) :=
        List.getElem?_eq_getElem (by rw [hlen_rot]; omega)
      rw [h1l, hg] at h1q
      injection h1q with h1eq
      have hidx : (1 + i) % (u.map (fun x => (x + r) % N)).length = (i + 1) % u.length := by
        rw [hlen_ur, hu_len, Nat.add_comm]
      simp only [hidx, List.getElem_map] at h1eq
      exact h1eq.symm
    rw [hrot_pos, heq_rot] at hnot
    constructor
    · intro hsum
      apply hnot
      refine ⟨_, x0, x1, rest, rfl, Or.inl ?_, rfl⟩
      rw [hx0, hx1, hsum]
    · intro hsum
      apply hnot
      refine ⟨_, x0, x1, rest, rfl, Or.inr ?_, rfl⟩
      rw [hx0, hx1, hsum]
  dsimp only
  constructor
  · intro hab
    have hab' : (a + 1) % N = b := by simpa [a, b, hu_len] using hab
    by_cases ha1 : a + 1 < N
    · have hb_eq : b = a + 1 := by rw [← hab', Nat.mod_eq_of_lt ha1]
      obtain ⟨v, hv, hcv⟩ := rotHeight_iter_closed N (by omega) hlen hlt hrotH u hu 0
      have hc := hcheck 0 (by omega) v hv hcv
      simp only [Nat.add_zero, Nat.mod_eq_of_lt haN, Nat.mod_eq_of_lt hbN] at hc
      exact hc.1 hb_eq.symm
    · have ha_eq : a = N - 1 := by omega
      have hb_eq : b = 0 := by rw [← hab', ha_eq, show N - 1 + 1 = N by omega, Nat.mod_self]
      obtain ⟨v, hv, hcv⟩ := rotHeight_iter_closed N (by omega) hlen hlt hrotH u hu 1
      have hc := hcheck 1 (by omega) v hv hcv
      rw [ha_eq, hb_eq, show N - 1 + 1 = N by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < N)] at hc
      exact hc.1 rfl
  · intro hba
    have hba' : (b + 1) % N = a := by simpa [a, b, hu_len] using hba
    by_cases hb1 : b + 1 < N
    · have ha_eq : a = b + 1 := by rw [← hba', Nat.mod_eq_of_lt hb1]
      obtain ⟨v, hv, hcv⟩ := rotHeight_iter_closed N (by omega) hlen hlt hrotH u hu 0
      have hc := hcheck 0 (by omega) v hv hcv
      simp only [Nat.add_zero, Nat.mod_eq_of_lt haN, Nat.mod_eq_of_lt hbN] at hc
      exact hc.2 ha_eq.symm
    · have hb_eq : b = N - 1 := by omega
      have ha_eq : a = 0 := by rw [← hba', hb_eq, show N - 1 + 1 = N by omega, Nat.mod_self]
      obtain ⟨v, hv, hcv⟩ := rotHeight_iter_closed N (by omega) hlen hlt hrotH u hu 1
      have hc := hcheck 1 (by omega) v hv hcv
      rw [ha_eq, hb_eq, show N - 1 + 1 = N by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < N)] at hc
      exact hc.2 rfl

private theorem no_tMinus_gShift_adj {N m r a b : Nat} (hN : N ≥ 5)
    (ha : a < N) (hb : b < N) (hab_ne : a ≠ b)
    (h1 : (a + 1) % N ≠ b) (h2 : (b + 1) % N ≠ a)
    (hm : m ≤ N) (_hr : r < N + 2) :
    let ga := (gShift m a + r) % (N + 2)
    let gb := (gShift m b + r) % (N + 2)
    ga + 1 ≠ gb ∧ gb + 1 ≠ ga := by
  have hsingle : ∀ x y, x < N → y < N → x ≠ y → (x + 1) % N ≠ y → (y + 1) % N ≠ x →
      (gShift m x + r) % (N + 2) + 1 ≠ (gShift m y + r) % (N + 2) := by
    intro x y hx hy hxy hxy1 hyx1 hsum
    have hgx : gShift m x < N + 2 := by unfold gShift; split <;> omega
    have hgy : gShift m y < N + 2 := by unfold gShift; split <;> omega
    have hmod_eq : ((gShift m x + 1) % (N + 2) + r) % (N + 2) = (gShift m y + r) % (N + 2) := by
      rw [Nat.add_mod ((gShift m x + 1) % (N + 2)), Nat.mod_mod, ← Nat.add_mod]
      have hcomm : gShift m x + 1 + r = (gShift m x + r) + 1 := by omega
      rw [hcomm, Nat.add_mod (gShift m x + r) 1 (N + 2), Nat.mod_eq_of_lt (by omega : 1 < N + 2),
          hsum, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
    have hcancel := add_mod_cancel_right (by omega : 0 < N + 2) (Nat.mod_lt _ (by omega)) hgy hmod_eq
    unfold gShift at hcancel hgx hgy
    by_cases hxN : x + 1 < N <;> by_cases hxm : x < m <;> by_cases hym : y < m
    · simp [hxm, hym] at hcancel
      rw [Nat.mod_eq_of_lt (by omega : x + 1 < N + 2)] at hcancel
      exact hxy1 (by rw [Nat.mod_eq_of_lt hxN, hcancel])
    · simp [hxm, hym] at hcancel
      rw [Nat.mod_eq_of_lt (by omega : x + 1 < N + 2)] at hcancel
      exact hyx1 (by rw [Nat.mod_eq_of_lt (by omega : y + 1 < N)]; omega)
    · simp [hxm, hym] at hcancel
      by_cases hlt : x + 3 < N + 2
      · rw [Nat.mod_eq_of_lt hlt] at hcancel; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hcancel; omega
    · simp [hxm, hym] at hcancel
      by_cases hlt : x + 3 < N + 2
      · rw [Nat.mod_eq_of_lt hlt] at hcancel; exact hxy1 (by rw [Nat.mod_eq_of_lt hxN]; omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hcancel; omega
    · have hx_eq : x = N - 1 := by omega
      subst hx_eq
      simp [hxm, hym] at hcancel
      rw [Nat.mod_eq_of_lt (by omega : N - 1 + 1 < N + 2)] at hcancel
      omega
    · have hx_eq : x = N - 1 := by omega
      subst hx_eq
      simp [hxm, hym] at hcancel
      rw [Nat.mod_eq_of_lt (by omega : N - 1 + 1 < N + 2)] at hcancel
      omega
    · have hx_eq : x = N - 1 := by omega
      subst hx_eq
      simp [hxm, hym] at hcancel
      rw [show N - 1 + 2 + 1 = N + 2 by omega, Nat.mod_self] at hcancel
      have hy0 : y = 0 := by omega
      have h0 : (N - 1 + 1) % N = 0 := by rw [show N - 1 + 1 = N by omega, Nat.mod_self]
      exact hxy1 (by rw [h0, hy0])
    · have hx_eq : x = N - 1 := by omega
      subst hx_eq
      simp [hxm, hym] at hcancel
      rw [show N - 1 + 2 + 1 = N + 2 by omega, Nat.mod_self] at hcancel
      omega
  exact ⟨hsingle a b ha hb hab_ne h1 h2, hsingle b a hb ha hab_ne.symm h2 h1⟩

theorem tPlusAt_rotHeight_gen (u : Word) (N : Nat) (_hlen : u.length = N) (hlt : ∀ x ∈ u, x < N)
    (j m r : Nat) (_hj : j ≤ N) (hm : m ≤ N) (rev : Bool) :
    (m + r ≤ N → (tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)) =
        tPlusAt (u.map (fun x => (x + r % N) % N)) j (m + r) rev) ∧
    (N + 2 ≤ m + r → r < N + 2 → r ≥ 2 ∧ (tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)) =
        tPlusAt (u.map (fun x => (x + (r - 2)) % N)) j (m + r - (N + 2)) rev) := by
  unfold tPlusAt
  simp only [List.map_append, List.map_take, List.map_drop, List.map_map]
  constructor
  · intro hmr
    have hp : (if rev then [m + 1, m] else [m, m + 1]).map (fun x => (x + r) % (N + 2)) =
        (if rev then [m + r + 1, m + r] else [m + r, m + r + 1]) := by
      cases rev <;> simp [Nat.mod_eq_of_lt (by omega : m + 1 + r < N + 2),
        Nat.mod_eq_of_lt (by omega : m + r < N + 2)] <;> omega
    have hgp : u.map ((fun x => (x + r) % (N + 2)) ∘ gShift m) =
        u.map (gShift (m + r) ∘ fun x => (x + r % N) % N) := by
      apply List.map_congr_left
      intro x hx
      have hxN := hlt x hx
      dsimp [Function.comp, gShift]
      by_cases hxm : x < m
      · have hrN : r < N := by omega
        have hxr : x + r < N := by omega
        have h1 : x + r < m + r := by omega
        rw [Nat.mod_eq_of_lt hrN, Nat.mod_eq_of_lt hxr]
        simp only [hxm, h1, ↓reduceIte]
        exact Nat.mod_eq_of_lt (by omega)
      · have hrN_cases : r < N ∨ r = N := by omega
        rcases hrN_cases with hrN | hreq
        · rw [Nat.mod_eq_of_lt hrN]
          by_cases hxr : x + r < N
          · have h1 : ¬ (x + r < m + r) := by omega
            rw [Nat.mod_eq_of_lt hxr]
            simp only [hxm, h1, ↓reduceIte]
            rw [Nat.mod_eq_of_lt (by omega : x + 2 + r < N + 2)]
            omega
          · have hge : N ≤ x + r := by omega
            have hmod : (x + r) % N = x + r - N := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            have h1 : x + r - N < m + r := by omega
            rw [hmod]
            simp only [hxm, h1, ↓reduceIte]
            have hge2 : N + 2 ≤ x + 2 + r := by omega
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
            omega
        · rw [hreq]
          have hm0 : m = 0 := by omega
          subst hm0
          have h1 : x < 0 + N := by omega
          simp only [hxm, ↓reduceIte, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hxN, h1]
          have hge2 : N + 2 ≤ x + 2 + N := by omega
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
          omega
    rw [hp, hgp]
  · intro hmr hr
    have hr2 : r ≥ 2 := by omega
    refine ⟨hr2, ?_⟩
    have hp : (if rev then [m + 1, m] else [m, m + 1]).map (fun x => (x + r) % (N + 2)) =
        (if rev then [m + r - (N + 2) + 1, m + r - (N + 2)] else [m + r - (N + 2), m + r - (N + 2) + 1]) := by
      cases rev <;> simp
      · exact ⟨by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; try omega,
               by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; try omega⟩
      · exact ⟨by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; try omega,
               by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; try omega⟩
    have hgp : u.map ((fun x => (x + r) % (N + 2)) ∘ gShift m) =
        u.map (gShift (m + r - (N + 2)) ∘ fun x => (x + (r - 2)) % N) := by
      apply List.map_congr_left
      intro x hx
      have hxN := hlt x hx
      dsimp [Function.comp, gShift]
      by_cases hxm : x < m
      · by_cases hxr : x + r < N + 2
        · have hmodN : (x + (r - 2)) % N = x + r - 2 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h1 : ¬ (x + r - 2 < m + r - (N + 2)) := by omega
          rw [hmodN]
          simp only [hxm, h1, ↓reduceIte]
          rw [Nat.mod_eq_of_lt hxr]
          omega
        · have hge2 : N + 2 ≤ x + r := by omega
          have hgeN : N ≤ x + (r - 2) := by omega
          have hmodN : (x + (r - 2)) % N = x + r - 2 - N := by
            rw [Nat.mod_eq_sub_mod hgeN, Nat.mod_eq_of_lt (by omega)]; omega
          have h1 : x + r - 2 - N < m + r - (N + 2) := by omega
          rw [hmodN]
          simp only [hxm, h1, ↓reduceIte]
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
          omega
      · have hge2 : N + 2 ≤ x + 2 + r := by omega
        have hgeN : N ≤ x + (r - 2) := by omega
        have hmodN : (x + (r - 2)) % N = x + r - 2 - N := by
          rw [Nat.mod_eq_sub_mod hgeN, Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : ¬ (x + r - 2 - N < m + r - (N + 2)) := by omega
        rw [hmodN]
        simp only [hxm, h1, ↓reduceIte]
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hp, hgp]

/-! ### Full Theorem 1.1(2): General N-generic 1-Step Super-Rigidity

We prove that every `TMinusAtHead` from any cyclic/height rotation of `tPlusAt u j m rev`
returns to the `G0`-orbit, and every `XMoveAtZero` at any height shift `r` reduces via
height-shift equivariance (or modularity in the wrap case `m + r = N + 1`) to checking
`XMoveAtZero` solely at `r = 0` (`tPlusAt u j m rev`). Consequently, finite checks over `G0`
and its `r = 0` `tPlusAt` extensions prove full `ReachableBounded (N + 2)` lock-in. -/

def InOrbit (G0 : List Word) (p : Word) : Prop :=
  ∃ u ∈ G0, CyclicEq p u

def InTPlusOrbit (G0 : List Word) (N : Nat) (w : Word) : Prop :=
  ∃ u ∈ G0, ∃ j < N, ∃ m ≤ N, ∃ rev : Bool, ∃ r < N + 2,
    CyclicEq w ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)))

private theorem rotPos_perm (k : Nat) (p : Word) : (rotPos k p).Perm p := by
  by_cases hp : p.length = 0
  · have hp0 : p = [] := List.length_eq_zero_iff.mp hp
    subst hp0; simp [rotPos]
  · unfold rotPos
    simp only [hp, ↓reduceIte]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])

private theorem nodup_rotPos_gen (k : Nat) (p : Word) (hnd : p.Nodup) :
    (rotPos k p).Nodup :=
  (rotPos_perm k p).nodup_iff.mpr hnd

private theorem nodup_map_addMod (M : Nat) (hM : 0 < M) (L : List Nat) (hnd : L.Nodup)
    (hlt : ∀ x ∈ L, x < M) (c : Nat) : (L.map (fun x => (x + c) % M)).Nodup :=
  nodup_map_lt_gen M L hnd hlt _ (fun _ _ hx hy h => add_mod_cancel_right hM hx hy h)

private theorem mem_rotPos_mem {k : Nat} {p : Word} {x : Nat} (hx : x ∈ rotPos k p) : x ∈ p :=
  (rotPos_perm k p).mem_iff.mp hx

private theorem nodup_adj_ne : ∀ (l : List Nat) (i : Nat) (hi1 : i + 1 < l.length),
    l.Nodup → l[i]'(by omega) ≠ l[i + 1]'hi1
  | [], _, hi1, _ => by simp at hi1
  | x :: rest, 0, hi1, hnd => by
    intro heq
    have hnotin := (List.nodup_cons.mp hnd).1
    have hmem : rest[0]'(by simp at hi1; omega) ∈ rest := List.getElem_mem _
    have heq' : x = rest[0]'(by simp at hi1; omega) := by simpa using heq
    exact hnotin (heq' ▸ hmem)
  | _ :: rest, i + 1, hi1, hnd =>
    nodup_adj_ne rest i (by simp at hi1; omega) (List.nodup_cons.mp hnd).2

private theorem nodup_last_notin {init : List Nat} {xₙ : Nat} (hnd : (init ++ [xₙ]).Nodup) :
    xₙ ∉ init := fun hx =>
  (List.nodup_append.mp hnd).2.2 xₙ hx xₙ (by simp) rfl

private theorem getElem_congr_idx {l : List Nat} {i j : Nat} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

private theorem getElem_cons2_map_at {p0 p1 : Nat} {L : List Nat} {f : Nat → Nat}
    {idx i : Nat} (hidx : idx = i + 2) (hi : i < L.length)
    (hbound : idx < (p0 :: p1 :: L.map f).length) :
    (p0 :: p1 :: L.map f)[idx]'hbound = f (L[i]'hi) := by
  subst hidx
  simp only [List.getElem_cons_succ, List.getElem_map]

private theorem rotPos_cons_adj_eq {z : Word} {k : Nat} {a b : Nat} {rest : Word}
    (hpos : 0 < z.length) (hrot : rotPos k z = a :: b :: rest) :
    a = z[k % z.length]'(Nat.mod_lt _ hpos) ∧
    b = z[(k + 1) % z.length]'(Nat.mod_lt _ hpos) := by
  have hlen : (rotPos k z).length = z.length := rotPos_length k z
  have hge2 : 2 ≤ (rotPos k z).length := by rw [hrot]; simp
  have ha : a = z[k % z.length]'(Nat.mod_lt _ hpos) := by
    have h0q : (rotPos k z)[0]? = some a := by rw [hrot]; rfl
    have h0l : (rotPos k z)[0]? = some ((rotPos k z)[0]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    rw [h0l, rotPos_getElem hpos k 0 (by omega)] at h0q
    injection h0q with h0eq
    simpa [Nat.zero_add] using h0eq.symm
  have hb : b = z[(k + 1) % z.length]'(Nat.mod_lt _ hpos) := by
    have h1q : (rotPos k z)[1]? = some b := by rw [hrot]; rfl
    have h1l : (rotPos k z)[1]? = some ((rotPos k z)[1]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    rw [h1l, rotPos_getElem hpos k 1 (by omega)] at h1q
    injection h1q with h1eq
    simpa [Nat.add_comm 1 k] using h1eq.symm
  exact ⟨ha, hb⟩

private theorem noModTMinus_map_addMod {p : Word} (hpos : 0 < p.length)
    (hlt : ∀ x ∈ p, x < p.length) (h : NoModTMinus p) (c : Nat) :
    NoModTMinus (p.map (fun x => (x + c) % p.length)) := by
  intro i hi
  have hlen : (p.map (fun x => (x + c) % p.length)).length = p.length := List.length_map _
  have hiN : i < p.length := hlen ▸ hi
  have hi1N : (i + 1) % p.length < p.length := Nat.mod_lt _ hpos
  have h0 := h i hiN
  dsimp at h0 ⊢
  simp only [hlen, List.getElem_map]
  have haN : p[i]'hiN < p.length := hlt _ (List.getElem_mem hiN)
  have hbN : p[(i + 1) % p.length]'hi1N < p.length := hlt _ (List.getElem_mem hi1N)
  have hsingle : ∀ a b, a < p.length → b < p.length → (a + 1) % p.length ≠ b →
      ((a + c) % p.length + 1) % p.length ≠ (b + c) % p.length := by
    intro a b ha hb hne heq
    have h1 : ((a + 1) % p.length + c) % p.length = (b + c) % p.length := by
      have hLHS : ((a + c) % p.length + 1) % p.length = ((a + 1) % p.length + c) % p.length := by
        calc ((a + c) % p.length + 1) % p.length
            = (a + c + 1) % p.length := Nat.mod_add_mod (a + c) p.length 1
          _ = ((a + 1) + c) % p.length := by rw [Nat.add_right_comm a c 1]
          _ = ((a + 1) % p.length + c) % p.length := (Nat.mod_add_mod (a + 1) p.length c).symm
      rw [← hLHS]; exact heq
    exact hne (add_mod_cancel_right hpos (Nat.mod_lt _ hpos) hb h1)
  exact ⟨hsingle _ _ haN hbN h0.1, hsingle _ _ hbN haN h0.2⟩

private theorem symWord_addMod_eq (z : Word) (M r : Nat) (hM : 0 < M)
    (hlen : z.length = M) (hlt : ∀ x ∈ z, x < M) :
    symWord (z.map (fun x => (x + r) % M)) =
      (symWord z).map (fun x => (x + (M - r % M) % M) % M) := by
  unfold symWord
  simp only [List.length_map, hlen, List.map_reverse, List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro x hx
  have hxM := hlt x hx
  dsimp [Function.comp]
  by_cases hr0 : r % M = 0
  · have hxr : (x + r) % M = x := by
      rw [← Nat.add_mod_mod x r M, hr0, Nat.add_zero, Nat.mod_eq_of_lt hxM]
    have hm0 : (M - r % M) % M = 0 := by rw [hr0, Nat.sub_zero, Nat.mod_self]
    rw [hxr, hm0, Nat.add_zero, Nat.mod_eq_of_lt (by omega : M - 1 - x < M)]
  · have hr0_lt : r % M < M := Nat.mod_lt _ hM
    have hm_lt : M - r % M < M := by omega
    rw [Nat.mod_eq_of_lt hm_lt, ← Nat.add_mod_mod x r M]
    by_cases hsum : x + r % M < M
    · rw [Nat.mod_eq_of_lt hsum]
      have h1 : M - 1 - x + (M - r % M) = M + (M - 1 - (x + r % M)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : M - 1 - (x + r % M) < M)]
    · have hge : M ≤ x + r % M := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : x + r % M - M < M),
          Nat.mod_eq_of_lt (by omega : M - 1 - x + (M - r % M) < M)]
      omega

theorem symWord_tPlusAt_gen (u : Word) (N j m : Nat) (rev : Bool)
    (hlen : u.length = N) (hlt : ∀ x ∈ u, x < N) (hj : j ≤ N) (hm : m ≤ N) :
    symWord (tPlusAt u j m rev) = tPlusAt (symWord u) (N - j) (N - m) rev := by
  have hj_u : j ≤ u.length := by rw [hlen]; exact hj
  have hlen_t : (tPlusAt u j m rev).length = N + 2 := by
    rw [tPlusAt_length u j m rev hj_u, hlen]
  have hrev_decomp : u.reverse = (u.drop j).reverse ++ (u.take j).reverse := by
    have h1 : u.take j ++ u.drop j = u := List.take_append_drop j u
    rw [← h1, List.reverse_append]
    simp [List.take_append_drop]
  have hdrop_len : ((u.drop j).reverse).length = N - j := by simp [hlen]
  have hrev_take : u.reverse.take (N - j) = (u.drop j).reverse := by
    rw [hrev_decomp, ← hdrop_len, List.take_left]
  have hrev_drop : u.reverse.drop (N - j) = (u.take j).reverse := by
    rw [hrev_decomp, ← hdrop_len, List.drop_left]
  change (tPlusAt u j m rev).reverse.map (fun x => (tPlusAt u j m rev).length - 1 - x) =
    tPlusAt (u.reverse.map (fun x => u.length - 1 - x)) (N - j) (N - m) rev
  rw [hlen_t, hlen]
  unfold tPlusAt
  simp only [List.reverse_append, List.map_append, ← List.map_reverse,
    ← List.map_take, ← List.map_drop, List.map_map, hrev_take, hrev_drop, List.append_assoc]
  have hg : ∀ (L : List Nat), (∀ x ∈ L, x < N) →
      L.map ((fun x => N + 2 - 1 - x) ∘ gShift m) =
      L.map (gShift (N - m) ∘ fun x => N - 1 - x) := by
    intro L hL
    apply List.map_congr_left
    intro x hx
    have hxN := hL x hx
    dsimp [Function.comp, gShift]
    by_cases hxm : x < m
    · have h1 : ¬ (N - 1 - x < N - m) := by omega
      simp only [hxm, h1, ↓reduceIte]; omega
    · have h1 : N - 1 - x < N - m := by omega
      simp only [hxm, h1, ↓reduceIte]; omega
  have hp : ((if rev then [m + 1, m] else [m, m + 1]).reverse).map (fun x => N + 2 - 1 - x) =
      if rev then [N - m + 1, N - m] else [N - m, N - m + 1] := by
    cases rev <;> simp <;> omega
  have hLdrop : ∀ x ∈ (u.drop j).reverse, x < N := fun x hx =>
    hlt x (List.mem_of_mem_drop (List.mem_reverse.mp hx))
  have hLtake : ∀ x ∈ (u.take j).reverse, x < N := fun x hx =>
    hlt x (List.mem_of_mem_take (List.mem_reverse.mp hx))
  rw [hg _ hLdrop, hg _ hLtake, hp]

private theorem tMinus_after_tPlus_zero {u v : Word} {N j m : Nat} {rev : Bool}
    (hN : N ≥ 5) (hlen : u.length = N) (hnd : u.Nodup) (hlt : ∀ x ∈ u, x < N)
    (hnoMod : NoModTMinus u) (hj : j ≤ N) (hm : m ≤ N)
    {s : Nat} (htm : TMinusAtHead (rotPos s (tPlusAt u j m rev)) v) :
    CyclicEq v u := by
  let u' := rotPos j u
  have hu'_len : u'.length = N := by rw [rotPos_length, hlen]
  have hu'_nd : u'.Nodup := nodup_rotPos_gen j u hnd
  have hu'_lt : ∀ x ∈ u', x < N := fun x hx => hlt x (mem_rotPos_mem hx)
  have hu'_noMod : NoModTMinus u' := noModTMinus_rotPos hnoMod j
  have hu'_cyc : CyclicEq u' u := cyclicEq_symm ⟨j, rfl⟩
  have hcyc_t : CyclicEq (rotPos s (tPlusAt u j m rev)) (tPlusAt u' 0 m rev) :=
    cyclicEq_trans (cyclicEq_symm ⟨s, rfl⟩) (tPlusAt_cyclicEq_zero u j m (by rw [hlen]; exact hj) rev)
  rcases cyclicEq_symm hcyc_t with ⟨k_raw, hk_raw⟩
  let k := k_raw % (N + 2)
  have ht0_len : (tPlusAt u' 0 m rev).length = N + 2 := by
    rw [tPlusAt_length _ _ _ _ (Nat.zero_le _), hu'_len]
  have hklt : k < N + 2 := Nat.mod_lt _ (by omega)
  have hrot_eq : rotPos s (tPlusAt u j m rev) = rotPos k (tPlusAt u' 0 m rev) := by
    rw [← hk_raw]
    unfold k
    rw [← ht0_len, rotPos_mod]
  rw [hrot_eq] at htm
  have hv_u' : CyclicEq v u' := by
    have ht0_def : tPlusAt u' 0 m rev = (if rev then [m + 1, m] else [m, m + 1]) ++ u'.map (gShift m) := by
      simp [tPlusAt]
    by_cases hk0 : k = 0
    · rw [hk0, rotPos_zero, ht0_def] at htm
      rcases htm with ⟨a, b, rest, hlist, _, rfl⟩
      have hrest : rest = u'.map (gShift m) ∧ min a b = m := by
        cases rev <;> simp at hlist <;> rcases hlist with ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, by omega⟩
      rcases hrest with ⟨rfl, hmin⟩
      rw [hmin, List.map_map]
      have hcongr : u'.map ((fun x => if x < m then x else x - 2) ∘ gShift m) = u' := by
        calc u'.map ((fun x => if x < m then x else x - 2) ∘ gShift m)
            = u'.map id := by
              apply List.map_congr_left
              intro x _
              dsimp [Function.comp, gShift]
              split <;> simp_all <;> omega
          _ = u' := List.map_id _
      rw [hcongr]
      exact cyclicEq_refl u'
    · by_cases hk1 : k = 1
      · rcases hu'eq : u' with _ | ⟨x₀, rest_u⟩
        · rw [hu'eq] at hu'_len; simp at hu'_len; omega
        · have hx₀_notin : x₀ ∉ rest_u := (List.nodup_cons.mp (hu'eq ▸ hu'_nd)).1
          rw [hk1, ht0_def, hu'eq] at htm
          have hrot1 : rotPos 1 ((if rev then [m + 1, m] else [m, m + 1]) ++ (x₀ :: rest_u).map (gShift m)) =
              (if rev then m else m + 1) :: gShift m x₀ :: (rest_u.map (gShift m) ++ [if rev then m + 1 else m]) := by
            have hwrap := rotPos_append_swap_gen [if rev then m + 1 else m]
              ((if rev then m else m + 1) :: (x₀ :: rest_u).map (gShift m)) (by left; simp)
            have hrew : (if rev then [m + 1, m] else [m, m + 1]) ++ (x₀ :: rest_u).map (gShift m) =
                [if rev then m + 1 else m] ++ ((if rev then m else m + 1) :: (x₀ :: rest_u).map (gShift m)) := by
              cases rev <;> rfl
            rw [hrew, show ([if rev then m + 1 else m] : List Nat).length = 1 by rfl |>.symm]
            simpa using hwrap
          rw [hrot1] at htm
          rcases htm with ⟨a, b, rest, hlist, hab, rfl⟩
          injection hlist with ha_eq hlist2
          injection hlist2 with hb_eq hrest_eq
          subst ha_eq; subst hb_eq; subst hrest_eq
          have hv_eq : (rest_u.map (gShift m) ++ [if rev then m + 1 else m]).map
              (fun x => if x < min (if rev then m else m + 1) (gShift m x₀) then x else x - 2) =
              rest_u ++ [x₀] := by
            cases rev
            · simp only [Bool.false_eq_true, ↓reduceIte] at hab ⊢
              unfold gShift at hab
              have hx₀_eq : x₀ = m ∧ ¬ (x₀ < m) := by split at hab <;> omega
              have hmin : min (m + 1) (gShift m x₀) = m + 1 := by
                unfold gShift; simp only [hx₀_eq.2, ↓reduceIte]; omega
              rw [hmin]
              simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
              have h1 : rest_u.map ((fun x => if x < m + 1 then x else x - 2) ∘ gShift m) = rest_u := by
                calc rest_u.map ((fun x => if x < m + 1 then x else x - 2) ∘ gShift m)
                    = rest_u.map id := by
                      apply List.map_congr_left
                      intro y hy
                      have hy_ne : y ≠ m := fun heq => hx₀_notin ((heq.trans hx₀_eq.1.symm) ▸ hy)
                      dsimp [Function.comp, gShift]
                      by_cases hym : y < m
                      · have h1' : y < m + 1 := by omega
                        simp [hym, h1']
                      · have h1' : ¬ (y + 2 < m + 1) := by omega
                        simp [hym, h1']; try omega
                  _ = rest_u := List.map_id _
              have h2 : (if m < m + 1 then m else m - 2) = x₀ := by
                have hlt1 : m < m + 1 := by omega
                simp [hlt1, hx₀_eq.1]
              rw [h1, h2]
            · simp only [↓reduceIte] at hab ⊢
              unfold gShift at hab
              have hx₀_eq : x₀ < m ∧ x₀ + 1 = m := by split at hab <;> omega
              have hmin : min m (gShift m x₀) = x₀ := by
                unfold gShift; simp only [hx₀_eq.1, ↓reduceIte]; omega
              rw [hmin]
              simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
              have h1 : rest_u.map ((fun x => if x < x₀ then x else x - 2) ∘ gShift m) = rest_u := by
                calc rest_u.map ((fun x => if x < x₀ then x else x - 2) ∘ gShift m)
                    = rest_u.map id := by
                      apply List.map_congr_left
                      intro y hy
                      have hy_ne : y ≠ x₀ := fun heq => hx₀_notin (heq ▸ hy)
                      dsimp [Function.comp, gShift]
                      by_cases hym : y < m
                      · have hy_lt : y < x₀ := by omega
                        simp [hym, hy_lt]
                      · have h1' : ¬ (y + 2 < x₀) := by omega
                        simp [hym, h1']; try omega
                  _ = rest_u := List.map_id _
              have h2 : (if m + 1 < x₀ then m + 1 else m + 1 - 2) = x₀ := by
                have hlt1 : ¬ (m + 1 < x₀) := by omega
                simp [hlt1]; omega
              rw [h1, h2]
          rw [hv_eq]
          refine ⟨rest_u.length, ?_⟩
          rw [← List.singleton_append]
          exact rotPos_append_swap_gen rest_u [x₀] (by right; simp)
      · by_cases hklast : k = N + 1
        · have hu'_split : u' = u'.take (N - 1) ++ u'.drop (N - 1) := (List.take_append_drop (N - 1) u').symm
          have hdrop_len : (u'.drop (N - 1)).length = 1 := by simp [hu'_len]; omega
          rcases hdrop_eq : u'.drop (N - 1) with _ | ⟨xₙ, htail⟩
          · rw [hdrop_eq] at hdrop_len; simp at hdrop_len
          · have htail_len : htail.length = 0 := by rw [hdrop_eq, List.length_cons] at hdrop_len; omega
            have htail_nil : htail = [] := List.length_eq_zero_iff.mp htail_len
            subst htail_nil
            let init_u := u'.take (N - 1)
            have hu'eq : u' = init_u ++ [xₙ] := by rw [← hdrop_eq]; exact hu'_split
            have hinit_len : init_u.length = N - 1 := by simp [init_u, hu'_len]; try omega
            have hxₙ_notin : xₙ ∉ init_u := nodup_last_notin (hu'eq ▸ hu'_nd)
            rw [hklast, ht0_def, hu'eq] at htm
            have hsw_t : rotPos (N + 1) ((if rev then [m + 1, m] else [m, m + 1]) ++ (init_u ++ [xₙ]).map (gShift m)) =
                gShift m xₙ :: (if rev then m + 1 else m) :: (if rev then m else m + 1) :: init_u.map (gShift m) := by
              have hassoc : (if rev then [m + 1, m] else [m, m + 1]) ++ (init_u ++ [xₙ]).map (gShift m) =
                  ((if rev then [m + 1, m] else [m, m + 1]) ++ init_u.map (gShift m)) ++ [gShift m xₙ] := by
                simp [List.append_assoc]
              have hleft_len : ((if rev then [m + 1, m] else [m, m + 1]) ++ init_u.map (gShift m)).length = N + 1 := by
                cases rev <;> simp [hinit_len] <;> omega
              rw [hassoc, ← hleft_len]
              rw [rotPos_append_swap_gen _ [gShift m xₙ] (by right; simp)]
              cases rev <;> simp
            rw [hsw_t] at htm
            rcases htm with ⟨a, b, rest, hlist, hab, rfl⟩
            injection hlist with ha_eq hlist2
            injection hlist2 with hb_eq hrest_eq
            subst ha_eq; subst hb_eq; subst hrest_eq
            have hv_eq : ((if rev then m else m + 1) :: init_u.map (gShift m)).map
                (fun x => if x < min (gShift m xₙ) (if rev then m + 1 else m) then x else x - 2) =
                xₙ :: init_u := by
              cases rev
              · simp only [Bool.false_eq_true, ↓reduceIte] at hab ⊢
                unfold gShift at hab
                have hxₙ_eq : xₙ < m ∧ xₙ + 1 = m := by split at hab <;> omega
                have hmin : min (gShift m xₙ) m = xₙ := by
                  unfold gShift; simp only [hxₙ_eq.1, ↓reduceIte]; omega
                rw [hmin]
                simp only [List.map_cons, List.map_map]
                have h1 : (if m + 1 < xₙ then m + 1 else m + 1 - 2) = xₙ := by
                  have hlt1 : ¬ (m + 1 < xₙ) := by omega
                  simp [hlt1]; omega
                have h2 : init_u.map ((fun x => if x < xₙ then x else x - 2) ∘ gShift m) = init_u := by
                  calc init_u.map ((fun x => if x < xₙ then x else x - 2) ∘ gShift m)
                      = init_u.map id := by
                        apply List.map_congr_left
                        intro y hy
                        have hy_ne : y ≠ xₙ := fun heq => hxₙ_notin (heq ▸ hy)
                        dsimp [Function.comp, gShift]
                        by_cases hym : y < m
                        · have hy_lt : y < xₙ := by omega
                          simp [hym, hy_lt]
                        · have h1' : ¬ (y + 2 < xₙ) := by omega
                          simp [hym, h1']; try omega
                    _ = init_u := List.map_id _
                rw [h1, h2]
              · simp only [↓reduceIte] at hab ⊢
                unfold gShift at hab
                have hxₙ_eq : xₙ = m ∧ ¬ (xₙ < m) := by split at hab <;> omega
                have hmin : min (gShift m xₙ) (m + 1) = m + 1 := by
                  unfold gShift; simp only [hxₙ_eq.2, ↓reduceIte]; omega
                rw [hmin]
                simp only [List.map_cons, List.map_map]
                have h1 : (if m < m + 1 then m else m - 2) = xₙ := by
                  have hlt1 : m < m + 1 := by omega
                  simp [hlt1, hxₙ_eq.1]
                have h2 : init_u.map ((fun x => if x < m + 1 then x else x - 2) ∘ gShift m) = init_u := by
                  calc init_u.map ((fun x => if x < m + 1 then x else x - 2) ∘ gShift m)
                      = init_u.map id := by
                        apply List.map_congr_left
                        intro y hy
                        have hy_ne : y ≠ m := fun heq => hxₙ_notin ((heq.trans hxₙ_eq.1.symm) ▸ hy)
                        dsimp [Function.comp, gShift]
                        by_cases hym : y < m
                        · have h1' : y < m + 1 := by omega
                          simp [hym, h1']
                        · have h1' : ¬ (y + 2 < m + 1) := by omega
                          simp [hym, h1']; try omega
                    _ = init_u := List.map_id _
                rw [h1, h2]
            rw [hv_eq, hu'eq]
            refine ⟨1, ?_⟩
            exact rotPos_append_swap_gen [xₙ] init_u (by left; simp)
        · -- 2 ≤ k ≤ N: consecutive elements in gp = u'.map (gShift m)
          let i := k - 2
          have hiN : i + 1 < N := by omega
          have hi_len : i < u'.length := by rw [hu'_len]; omega
          have hi1_len : i + 1 < u'.length := by rw [hu'_len]; omega
          rcases htm with ⟨a, b, rest, hlist, hab, _⟩
          have hpos_t : 0 < (tPlusAt u' 0 m rev).length := by rw [ht0_len]; omega
          obtain ⟨ha_get, hb_get⟩ := rotPos_cons_adj_eq hpos_t hlist
          have hk_mod : k % (tPlusAt u' 0 m rev).length = i + 2 := by
            rw [ht0_len, Nat.mod_eq_of_lt hklt]; omega
          have hk1_mod : (k + 1) % (tPlusAt u' 0 m rev).length = i + 3 := by
            rw [ht0_len, Nat.mod_eq_of_lt (by omega : k + 1 < N + 2)]; omega
          have hdrop : tPlusAt u' 0 m rev =
              (if rev then m + 1 else m) :: (if rev then m else m + 1) :: u'.map (gShift m) := by
            rw [ht0_def]; cases rev <;> rfl
          have ha_eq : a = gShift m (u'[i]'hi_len) := by
            rw [ha_get]
            simp only [hdrop]
            exact getElem_cons2_map_at (hdrop ▸ hk_mod) hi_len _
          have hb_eq : b = gShift m (u'[i + 1]'hi1_len) := by
            rw [hb_get]
            simp only [hdrop]
            exact getElem_cons2_map_at (hdrop ▸ hk1_mod) hi1_len _
          have hnoMod_i := hu'_noMod i hi_len
          dsimp at hnoMod_i
          have hi1_mod : (i + 1) % u'.length = i + 1 := by rw [hu'_len, Nat.mod_eq_of_lt hiN]
          simp only [hi1_mod] at hnoMod_i
          have hne_ab : u'[i]'hi_len ≠ u'[i + 1]'hi1_len := nodup_adj_ne u' i hi1_len hu'_nd
          have hgad := no_tMinus_gShift_adj hN (hu'_lt _ (List.getElem_mem hi_len))
            (hu'_lt _ (List.getElem_mem hi1_len)) hne_ab
            (by rw [← hu'_len]; exact hnoMod_i.1) (by rw [← hu'_len]; exact hnoMod_i.2)
            hm (by omega : 0 < N + 2)
          dsimp at hgad
          have hga_lt : gShift m (u'[i]'hi_len) < N + 2 := by
            have := hu'_lt _ (List.getElem_mem hi_len)
            unfold gShift; split <;> omega
          have hgb_lt : gShift m (u'[i + 1]'hi1_len) < N + 2 := by
            have := hu'_lt _ (List.getElem_mem hi1_len)
            unfold gShift; split <;> omega
          simp only [Nat.mod_eq_of_lt hga_lt, Nat.mod_eq_of_lt hgb_lt] at hgad
          rw [ha_eq, hb_eq] at hab
          rcases hab with h1 | h1
          · exact False.elim (hgad.1 h1)
          · exact False.elim (hgad.2 h1)
  exact cyclicEq_trans hv_u' hu'_cyc

private theorem tPlusAt_wrap_eq (u : Word) (N m r : Nat) (rev : Bool)
    (hlt : ∀ x ∈ u, x < N) (hm : m ≤ N) (hmr : m + r = N + 1) :
    (tPlusAt u 0 m rev).map (fun x => (x + r) % (N + 2)) =
      (if rev then [0, N + 1] else [N + 1, 0]) ++
      (u.map (fun x => (x + (N - m)) % N + 1)) := by
  unfold tPlusAt
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.map_append, List.map_map]
  have hp : (if rev then [m + 1, m] else [m, m + 1]).map (fun x => (x + r) % (N + 2)) =
      if rev then [0, N + 1] else [N + 1, 0] := by
    cases rev <;> simp
    · exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega,
             by rw [show m + 1 + r = N + 2 by omega, Nat.mod_self]⟩
    · exact ⟨by rw [show m + 1 + r = N + 2 by omega, Nat.mod_self],
             by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  have hu : u.map ((fun x => (x + r) % (N + 2)) ∘ gShift m) =
      u.map (fun x => (x + (N - m)) % N + 1) := by
    apply List.map_congr_left
    intro x hx
    have hxN := hlt x hx
    dsimp [Function.comp, gShift]
    by_cases hxm : x < m
    · simp only [hxm, ↓reduceIte]
      have h1 : x + r < N + 2 := by omega
      have h2 : x + (N - m) < N := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      omega
    · simp only [hxm, ↓reduceIte]
      have h1 : N + 2 ≤ x + 2 + r := by omega
      have h2 : N ≤ x + (N - m) := by omega
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : x + 2 + r - (N + 2) < N + 2)]
      rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega : x + (N - m) - N < N)]
      omega
  rw [hp, hu]

private theorem tMinus_after_tPlus_wrap {u_r v : Word} {N s : Nat} {rev : Bool}
    (hN : N ≥ 5) (hlen : u_r.length = N) (hnd : u_r.Nodup) (hlt : ∀ x ∈ u_r, x < N)
    (hnoMod : NoModTMinus u_r)
    (htm : TMinusAtHead (rotPos s ((if rev then [0, N + 1] else [N + 1, 0]) ++
      u_r.map (fun x => x + 1))) v) :
    ∃ c, CyclicEq v (u_r.map (fun x => (x + c) % N)) := by
  let z := (if rev then [0, N + 1] else [N + 1, 0]) ++ u_r.map (fun x => x + 1)
  have hz_len : z.length = N + 2 := by cases rev <;> simp [z, hlen] <;> omega
  let k := s % (N + 2)
  have hklt : k < N + 2 := Nat.mod_lt _ (by omega)
  have hrot_eq : rotPos s z = rotPos k z := by unfold k; rw [← hz_len, rotPos_mod]
  change TMinusAtHead (rotPos s z) v at htm
  rw [hrot_eq] at htm
  by_cases hk0 : k = 0
  · rw [hk0, rotPos_zero] at htm
    rcases htm with ⟨a, b, _, hlist, hab, _⟩
    cases rev <;> simp [z] at hlist <;> rcases hlist with ⟨rfl, rfl, _⟩ <;> omega
  · by_cases hk1 : k = 1
    · rcases hu_eq : u_r with _ | ⟨y₀, rest_y⟩
      · rw [hu_eq] at hlen; simp at hlen; omega
      · have hy₀N : y₀ < N := hlt y₀ (by rw [hu_eq]; simp)
        have hy₀_notin : y₀ ∉ rest_y := (List.nodup_cons.mp (hu_eq ▸ hnd)).1
        have hrot1 : rotPos 1 z =
            (if rev then N + 1 else 0) :: (y₀ + 1) ::
            (rest_y.map (fun x => x + 1) ++ [if rev then 0 else N + 1]) := by
          have hwrap := rotPos_append_swap_gen [if rev then 0 else N + 1]
            ((if rev then N + 1 else 0) :: (y₀ :: rest_y).map (fun x => x + 1)) (by left; simp)
          have hrew : z = [if rev then 0 else N + 1] ++
              ((if rev then N + 1 else 0) :: (y₀ :: rest_y).map (fun x => x + 1)) := by
            unfold z; rw [hu_eq]; cases rev <;> rfl
          rw [hrew, show ([if rev then 0 else N + 1] : List Nat).length = 1 by rfl |>.symm]
          simpa [List.append_assoc] using hwrap
        rw [hk1, hrot1] at htm
        rcases htm with ⟨a, b, rest, hlist, hab, rfl⟩
        injection hlist with ha_eq hlist2
        injection hlist2 with hb_eq hrest_eq
        subst ha_eq; subst hb_eq; subst hrest_eq
        cases rev
        · simp only [Bool.false_eq_true, ↓reduceIte] at hab ⊢
          have hy₀_eq : y₀ = 0 := by omega
          have hmin : min 0 (y₀ + 1) = 0 := by omega
          rw [hmin]
          have hv_eq : (rest_y.map (fun x => x + 1) ++ [N + 1]).map (fun x => if x < 0 then x else x - 2) =
              rest_y.map (fun x => (x + (N - 1)) % N) ++ [(y₀ + (N - 1)) % N] := by
            simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
            have h1 : rest_y.map ((fun x => if x < 0 then x else x - 2) ∘ fun x => x + 1) =
                rest_y.map (fun x => (x + (N - 1)) % N) := by
              apply List.map_congr_left
              intro y hy
              have hy_ne : y ≠ 0 := fun heq => hy₀_notin ((heq.trans hy₀_eq.symm) ▸ hy)
              have hyN : y < N := hlt y (by rw [hu_eq]; simp [hy])
              have hgeN : N ≤ y + (N - 1) := by omega
              dsimp [Function.comp]
              rw [Nat.mod_eq_sub_mod hgeN, Nat.mod_eq_of_lt (by omega : y + (N - 1) - N < N)]
              omega
            have h2 : (if N + 1 < 0 then N + 1 else N + 1 - 2) = (y₀ + (N - 1)) % N := by
              have hnot : ¬ (N + 1 < 0) := by omega
              simp only [hnot, ↓reduceIte, hy₀_eq, Nat.zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
            rw [h1, h2]
          rw [hv_eq]
          refine ⟨N - 1, (rest_y.map (fun x => (x + (N - 1)) % N)).length, ?_⟩
          rw [List.map_cons, ← List.singleton_append]
          exact rotPos_append_swap_gen (rest_y.map (fun x => (x + (N - 1)) % N)) [(y₀ + (N - 1)) % N] (by right; simp)
        · simp only [↓reduceIte] at hab ⊢
          have hy₀_eq : y₀ = N - 1 := by omega
          have hmin : min (N + 1) (y₀ + 1) = N := by omega
          rw [hmin]
          have hv_eq : (rest_y.map (fun x => x + 1) ++ [0]).map (fun x => if x < N then x else x - 2) =
              rest_y.map (fun x => (x + 1) % N) ++ [(y₀ + 1) % N] := by
            simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
            have h1 : rest_y.map ((fun x => if x < N then x else x - 2) ∘ fun x => x + 1) =
                rest_y.map (fun x => (x + 1) % N) := by
              apply List.map_congr_left
              intro y hy
              have hy_ne : y ≠ N - 1 := fun heq => hy₀_notin ((heq.trans hy₀_eq.symm) ▸ hy)
              have hyN : y < N := hlt y (by rw [hu_eq]; simp [hy])
              have hlt1 : y + 1 < N := by omega
              dsimp [Function.comp]
              simp only [hlt1, ↓reduceIte, Nat.mod_eq_of_lt hlt1]
            have h2 : (if 0 < N then 0 else 0 - 2) = (y₀ + 1) % N := by
              have hlt1 : 0 < N := by omega
              simp only [hlt1, ↓reduceIte, hy₀_eq, show N - 1 + 1 = N by omega, Nat.mod_self]
            rw [h1, h2]
          rw [hv_eq]
          refine ⟨1, (rest_y.map (fun x => (x + 1) % N)).length, ?_⟩
          rw [List.map_cons, ← List.singleton_append]
          exact rotPos_append_swap_gen (rest_y.map (fun x => (x + 1) % N)) [(y₀ + 1) % N] (by right; simp)
    · by_cases hklast : k = N + 1
      · have hu_split : u_r = u_r.take (N - 1) ++ u_r.drop (N - 1) := (List.take_append_drop (N - 1) u_r).symm
        have hdrop_len : (u_r.drop (N - 1)).length = 1 := by simp [hlen]; omega
        rcases hdrop_eq : u_r.drop (N - 1) with _ | ⟨yₙ, htail⟩
        · rw [hdrop_eq] at hdrop_len; simp at hdrop_len
        · have htail_len : htail.length = 0 := by rw [hdrop_eq, List.length_cons] at hdrop_len; omega
          have htail_nil : htail = [] := List.length_eq_zero_iff.mp htail_len
          subst htail_nil
          let init_y := u_r.take (N - 1)
          have hu_eq : u_r = init_y ++ [yₙ] := by rw [← hdrop_eq]; exact hu_split
          have hinit_len : init_y.length = N - 1 := by simp [init_y, hlen]; try omega
          have hyₙ_notin : yₙ ∉ init_y := nodup_last_notin (hu_eq ▸ hnd)
          have hyₙN : yₙ < N := hlt yₙ (by rw [hu_eq]; simp)
          have hsw_z : rotPos (N + 1) z =
              (yₙ + 1) :: (if rev then 0 else N + 1) :: (if rev then N + 1 else 0) :: init_y.map (fun x => x + 1) := by
            have hz_assoc : z = ((if rev then [0, N + 1] else [N + 1, 0]) ++ init_y.map (fun x => x + 1)) ++ [yₙ + 1] := by
              unfold z; rw [hu_eq]; simp [List.append_assoc]
            have hleft_len : ((if rev then [0, N + 1] else [N + 1, 0]) ++ init_y.map (fun x => x + 1)).length = N + 1 := by
              cases rev <;> simp [hinit_len] <;> omega
            have hsw := rotPos_append_swap_gen ((if rev then [0, N + 1] else [N + 1, 0]) ++ init_y.map (fun x => x + 1))
              [yₙ + 1] (by right; simp)
            rw [hleft_len] at hsw
            rw [hz_assoc, hsw]
            cases rev <;> simp
          rw [hklast, hsw_z] at htm
          rcases htm with ⟨a, b, rest, hlist, hab, rfl⟩
          injection hlist with ha_eq hlist2
          injection hlist2 with hb_eq hrest_eq
          subst ha_eq; subst hb_eq; subst hrest_eq
          cases rev
          · simp only [Bool.false_eq_true, ↓reduceIte] at hab ⊢
            have hyₙ_eq : yₙ = N - 1 := by omega
            have hmin : min (yₙ + 1) (N + 1) = N := by omega
            rw [hmin]
            have hv_eq : (0 :: init_y.map (fun x => x + 1)).map (fun x => if x < N then x else x - 2) =
                [(yₙ + 1) % N] ++ init_y.map (fun x => (x + 1) % N) := by
              simp only [List.map_cons, List.map_map, List.singleton_append]
              have h1 : (if 0 < N then 0 else 0 - 2) = (yₙ + 1) % N := by
                have hlt1 : 0 < N := by omega
                simp only [hlt1, ↓reduceIte, hyₙ_eq, show N - 1 + 1 = N by omega, Nat.mod_self]
              have h2 : init_y.map ((fun x => if x < N then x else x - 2) ∘ fun x => x + 1) =
                  init_y.map (fun x => (x + 1) % N) := by
                apply List.map_congr_left
                intro y hy
                have hy_ne : y ≠ N - 1 := fun heq => hyₙ_notin ((heq.trans hyₙ_eq.symm) ▸ hy)
                have hyN : y < N := hlt y (by rw [hu_eq]; simp [hy])
                have hlt1 : y + 1 < N := by omega
                dsimp [Function.comp]
                simp only [hlt1, ↓reduceIte, Nat.mod_eq_of_lt hlt1]
              rw [h1, h2]
            rw [hv_eq]
            refine ⟨1, 1, ?_⟩
            rw [hu_eq, List.map_append, List.map_cons, List.map_nil]
            exact rotPos_append_swap_gen [(yₙ + 1) % N] (init_y.map (fun x => (x + 1) % N)) (by left; simp)
          · simp only [↓reduceIte] at hab ⊢
            have hyₙ_eq : yₙ = 0 := by omega
            have hmin : min (yₙ + 1) 0 = 0 := by omega
            rw [hmin]
            have hv_eq : ((N + 1) :: init_y.map (fun x => x + 1)).map (fun x => if x < 0 then x else x - 2) =
                [(yₙ + (N - 1)) % N] ++ init_y.map (fun x => (x + (N - 1)) % N) := by
              simp only [List.map_cons, List.map_map, List.singleton_append]
              have h1 : (if N + 1 < 0 then N + 1 else N + 1 - 2) = (yₙ + (N - 1)) % N := by
                have hnot : ¬ (N + 1 < 0) := by omega
                simp only [hnot, ↓reduceIte, hyₙ_eq, Nat.zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
              have h2 : init_y.map ((fun x => if x < 0 then x else x - 2) ∘ fun x => x + 1) =
                  init_y.map (fun x => (x + (N - 1)) % N) := by
                apply List.map_congr_left
                intro y hy
                have hy_ne : y ≠ 0 := fun heq => hyₙ_notin ((heq.trans hyₙ_eq.symm) ▸ hy)
                have hyN : y < N := hlt y (by rw [hu_eq]; simp [hy])
                have hgeN : N ≤ y + (N - 1) := by omega
                dsimp [Function.comp]
                rw [Nat.mod_eq_sub_mod hgeN, Nat.mod_eq_of_lt (by omega : y + (N - 1) - N < N)]
                omega
              rw [h1, h2]
            rw [hv_eq]
            refine ⟨N - 1, 1, ?_⟩
            rw [hu_eq, List.map_append, List.map_cons, List.map_nil]
            exact rotPos_append_swap_gen [(yₙ + (N - 1)) % N] (init_y.map (fun x => (x + (N - 1)) % N)) (by left; simp)
      · -- 2 ≤ k ≤ N: consecutive elements y_i + 1, y_{i+1} + 1
        let i := k - 2
        have hiN : i + 1 < N := by omega
        have hi_len : i < u_r.length := by rw [hlen]; omega
        have hi1_len : i + 1 < u_r.length := by rw [hlen]; omega
        rcases htm with ⟨a, b, _, hlist, hab, _⟩
        have hpos_z : 0 < z.length := by rw [hz_len]; omega
        obtain ⟨ha_get, hb_get⟩ := rotPos_cons_adj_eq hpos_z hlist
        have hk_mod : k % z.length = i + 2 := by rw [hz_len, Nat.mod_eq_of_lt hklt]; omega
        have hk1_mod : (k + 1) % z.length = i + 3 := by rw [hz_len, Nat.mod_eq_of_lt (by omega : k + 1 < N + 2)]; omega
        have hdrop : z = (if rev then 0 else N + 1) :: (if rev then N + 1 else 0) :: u_r.map (fun x => x + 1) := by
          unfold z; cases rev <;> rfl
        have ha_eq : a = u_r[i]'hi_len + 1 := by
          rw [ha_get]
          simp only [hdrop]
          exact getElem_cons2_map_at (hdrop ▸ hk_mod) hi_len _
        have hb_eq : b = u_r[i + 1]'hi1_len + 1 := by
          rw [hb_get]
          simp only [hdrop]
          exact getElem_cons2_map_at (hdrop ▸ hk1_mod) hi1_len _
        have hnoMod_i := hnoMod i hi_len
        dsimp at hnoMod_i
        have hi1_mod : (i + 1) % u_r.length = i + 1 := by rw [hlen, Nat.mod_eq_of_lt hiN]
        simp only [hi1_mod] at hnoMod_i
        have hnoMod_i1 : (u_r[i]'hi_len + 1) % N ≠ u_r[i + 1]'hi1_len := by
          simpa only [hlen] using hnoMod_i.1
        have hnoMod_i2 : (u_r[i + 1]'hi1_len + 1) % N ≠ u_r[i]'hi_len := by
          simpa only [hlen] using hnoMod_i.2
        have haN := hlt _ (List.getElem_mem hi_len)
        have hbN := hlt _ (List.getElem_mem hi1_len)
        rw [ha_eq, hb_eq] at hab
        rcases hab with h1 | h1
        · have heq1 : u_r[i]'hi_len + 1 = u_r[i + 1]'hi1_len := by omega
          exact False.elim (hnoMod_i1 (by rw [Nat.mod_eq_of_lt (by omega : u_r[i]'hi_len + 1 < N), heq1]))
        · have heq2 : u_r[i + 1]'hi1_len + 1 = u_r[i]'hi_len := by omega
          exact False.elim (hnoMod_i2 (by rw [Nat.mod_eq_of_lt (by omega : u_r[i + 1]'hi1_len + 1 < N), heq2]))

theorem tMinus_after_tPlus_in_orbit {N : Nat} (hN : N ≥ 5) {G0 : List Word}
    (hG0 : ∀ u ∈ G0, IsPetalWord u ∧ u.length = N)
    (hrotH : ∀ u ∈ G0, ∃ v ∈ G0, CyclicEq (rotHeight u) v)
    (hnoTm : ∀ u ∈ G0, ∀ k < N, hasTMinusHeadB (rotPos k u) = false)
    {u v : Word} (hu : u ∈ G0) (j : Nat) (hj : j ≤ N) (m : Nat) (hm : m ≤ N) (rev : Bool)
    (r : Nat) (hr : r < N + 2) {w : Word}
    (hcw : CyclicEq w ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2))))
    (htm : TMinusAtHead w v) :
    InOrbit G0 v := by
  have hu_pw := (hG0 u hu).1
  have hu_len := (hG0 u hu).2
  have hu_nd := hu_pw.nodup
  have hu_lt : ∀ x ∈ u, x < N := fun x hx => hu_len ▸ hu_pw.mem_lt hx
  have hnoMod : NoModTMinus u :=
    noModTMinus_of_G0 (by omega) (fun a ha => (hG0 a ha).2)
      (fun a ha x hx => (hG0 a ha).2 ▸ (hG0 a ha).1.mem_lt hx) hrotH hnoTm hu
  rcases cyclicEq_symm hcw with ⟨s, hs⟩
  rw [← hs] at htm
  have hlt_shift : ∀ c, ∀ x ∈ u.map (fun x => (x + c) % N), x < N := by
    intro c x hx
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    exact Nat.mod_lt _ (by omega)
  have hnd_shift : ∀ c, (u.map (fun x => (x + c) % N)).Nodup := fun c =>
    nodup_map_addMod N (by omega) u hu_nd hu_lt c
  have hnoMod_shift : ∀ c, NoModTMinus (u.map (fun x => (x + c) % N)) := fun c => by
    have := noModTMinus_map_addMod (by omega : 0 < u.length) (fun x hx => hu_len ▸ hu_pw.mem_lt hx) hnoMod c
    simpa [hu_len] using this
  have hfinish : ∀ c, CyclicEq v (u.map (fun x => (x + c) % N)) → InOrbit G0 v := by
    intro c hc
    obtain ⟨v0, hv0G, hcv0⟩ := rotHeight_iter_closed N (by omega)
      (fun a ha => (hG0 a ha).2) (fun a ha x hx => (hG0 a ha).2 ▸ (hG0 a ha).1.mem_lt hx)
      hrotH u hu c
    exact ⟨v0, hv0G, cyclicEq_trans hc hcv0⟩
  by_cases hleN : m + r ≤ N
  · have htr := (tPlusAt_rotHeight_gen u N hu_len hu_lt j m r hj hm rev).1 hleN
    rw [htr] at htm
    have hv_ur := tMinus_after_tPlus_zero hN (by simp [hu_len]) (hnd_shift (r % N))
      (hlt_shift (r % N)) (hnoMod_shift (r % N)) hj (by omega : m + r ≤ N) htm
    exact hfinish (r % N) hv_ur
  · by_cases hgeN2 : N + 2 ≤ m + r
    · have ⟨_, htr⟩ := (tPlusAt_rotHeight_gen u N hu_len hu_lt j m r hj hm rev).2 hgeN2 hr
      rw [htr] at htm
      have hv_ur := tMinus_after_tPlus_zero hN (by simp [hu_len]) (hnd_shift (r - 2))
        (hlt_shift (r - 2)) (hnoMod_shift (r - 2)) hj (by omega : m + r - (N + 2) ≤ N) htm
      exact hfinish (r - 2) hv_ur
    · have hmr : m + r = N + 1 := by omega
      let u' := rotPos j u
      have hu'_len : u'.length = N := by rw [rotPos_length, hu_len]
      have hu'_nd : u'.Nodup := nodup_rotPos_gen j u hu_nd
      have hu'_lt : ∀ x ∈ u', x < N := fun x hx => hu_lt x (mem_rotPos_mem hx)
      have hnoMod_u' : NoModTMinus u' := noModTMinus_rotPos hnoMod j
      let u_r := u'.map (fun x => (x + (N - m)) % N)
      have hu_r_len : u_r.length = N := by simp [u_r, hu'_len]
      have hu_r_nd : u_r.Nodup := nodup_map_addMod N (by omega) u' hu'_nd hu'_lt (N - m)
      have hu_r_lt : ∀ x ∈ u_r, x < N := by
        intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact Nat.mod_lt _ (by omega)
      have hnoMod_u_r : NoModTMinus u_r := by
        have := noModTMinus_map_addMod (by omega : 0 < u'.length) (fun x hx => hu'_len ▸ hu'_lt x hx) hnoMod_u' (N - m)
        simpa [hu'_len] using this
      have hcyc_wrap : CyclicEq (rotPos s ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2))))
          ((if rev then [0, N + 1] else [N + 1, 0]) ++ u_r.map (fun x => x + 1)) := by
        have h1 := tPlusAt_cyclicEq_zero u j m (by rw [hu_len]; exact hj) rev
        have h2 : CyclicEq ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)))
            ((tPlusAt u' 0 m rev).map (fun x => (x + r) % (N + 2))) := by
          rcases h1 with ⟨k0, hk0⟩
          refine ⟨k0, ?_⟩
          rw [← rotPos_map_gen, hk0]
        rw [tPlusAt_wrap_eq u' N m r rev hu'_lt hm hmr] at h2
        have hu_r_map : u_r.map (fun x => x + 1) = u'.map (fun x => (x + (N - m)) % N + 1) := by
          simp [u_r, List.map_map]
        rw [hu_r_map]
        exact cyclicEq_trans (cyclicEq_symm ⟨s, rfl⟩) h2
      rcases cyclicEq_symm hcyc_wrap with ⟨s', hs'⟩
      rw [← hs'] at htm
      obtain ⟨c, hvc⟩ := tMinus_after_tPlus_wrap hN hu_r_len hu_r_nd hu_r_lt hnoMod_u_r htm
      have hmap_u' : u_r.map (fun x => (x + c) % N) = rotPos j (u.map (fun x => (x + ((N - m) + c)) % N)) := by
        unfold u_r u'
        rw [List.map_map, rotPos_map_gen]
        congr 1
        apply List.map_congr_left
        intro x _
        dsimp [Function.comp]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hmap_u'] at hvc
      exact hfinish ((N - m) + c) (cyclicEq_trans hvc (cyclicEq_symm ⟨j, rfl⟩))

private theorem mem_pairsAdj_idx : ∀ (L : List Nat) (a b : Nat), (a, b) ∈ pairsAdj L →
    ∃ idx, idx + 1 < L.length ∧ L[idx]? = some a ∧ L[idx + 1]? = some b
  | [], _, _, h => by simp [pairsAdj] at h
  | [_], _, _, h => by simp [pairsAdj] at h
  | x :: y :: rest, a, b, h => by
    simp only [pairsAdj, List.mem_cons] at h
    rcases h with heq | hmem
    · injection heq with ha hb
      exact ⟨0, by simp, by simp [ha], by simp [hb]⟩
    · obtain ⟨idx, hlen, h1, h2⟩ := mem_pairsAdj_idx rest a b hmem
      exact ⟨idx + 2, by simp; omega, h1, h2⟩

private theorem mem_pairsAtZero_idx {w : Word} {a b : Nat} (h : (a, b) ∈ pairsAtZero w) :
    ∃ idx, idx + 1 < w.length ∧ w[idx]? = some a ∧ w[idx + 1]? = some b := by
  cases w with
  | nil => simp [pairsAtZero] at h
  | cons c0 tail =>
    obtain ⟨idx, hlen, h1, h2⟩ := mem_pairsAdj_idx tail a b h
    exact ⟨idx + 1, by simp; omega, h1, h2⟩

theorem xMove_after_tPlus_reduces {N : Nat} (_hodd : N % 2 = 1) (hN : N ≥ 5) {G0 : List Word}
    (hG0 : ∀ u ∈ G0, IsPetalWord u ∧ u.length = N)
    (hrotH : ∀ u ∈ G0, ∃ v ∈ G0, CyclicEq (rotHeight u) v)
    (hnoTm : ∀ u ∈ G0, ∀ k < N, hasTMinusHeadB (rotPos k u) = false)
    (hnoX_TPlus : ∀ u ∈ G0, ∀ j < N, ∀ m ≤ N, ∀ rev : Bool, ∀ s < N + 2,
      hasXMoveAtZeroB (rotPos s (tPlusAt u j m rev)) = false)
    {u : Word} (hu : u ∈ G0) (j : Nat) (hj : j < N) (m : Nat) (hm : m ≤ N) (rev : Bool)
    (r : Nat) (hr : r < N + 2) {w q : Word}
    (hcw : CyclicEq w ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2))))
    (hx : XMoveAtZero w q) : False := by
  have hu_pw := (hG0 u hu).1
  have hu_len := (hG0 u hu).2
  have hu_lt : ∀ x ∈ u, x < N := fun x hx => hu_len ▸ hu_pw.mem_lt hx
  have hreduce_r0 : ∀ u₀ ∈ G0, ∀ j₀ ≤ N, ∀ m₀ ≤ N, ∀ rev₀ : Bool, ∀ w₀ q₀,
      CyclicEq w₀ (tPlusAt u₀ j₀ m₀ rev₀) → XMoveAtZero w₀ q₀ → False := by
    intro u₀ hu₀ j₀ hj₀ m₀ hm₀ rev₀ w₀ q₀ hc0 hx0
    have hu₀_len := (hG0 u₀ hu₀).2
    have hj₀_u : j₀ ≤ u₀.length := by rw [hu₀_len]; exact hj₀
    have h1 := tPlusAt_cyclicEq_zero u₀ j₀ m₀ hj₀_u rev₀
    have h2 : CyclicEq w₀ (tPlusAt (rotPos (j₀ % N) u₀) 0 m₀ rev₀) := by
      have hrot_mod : rotPos (j₀ % N) u₀ = rotPos j₀ u₀ := by rw [← hu₀_len, rotPos_mod]
      rw [hrot_mod]; exact cyclicEq_trans hc0 h1
    rcases cyclicEq_symm h2 with ⟨s0, hs0⟩
    have hlt_j : j₀ % N < N := Nat.mod_lt _ (by omega)
    have ht1 : CyclicEq (tPlusAt (rotPos (j₀ % N) u₀) 0 m₀ rev₀) (tPlusAt u₀ (j₀ % N) m₀ rev₀) :=
      cyclicEq_symm (tPlusAt_cyclicEq_zero u₀ (j₀ % N) m₀ (by rw [hu₀_len]; omega) rev₀)
    rcases cyclicEq_symm (cyclicEq_trans (cyclicEq_symm ⟨s0, hs0⟩) ht1) with ⟨s1, hs1⟩
    have hs1_mod : s1 % (N + 2) < N + 2 := Nat.mod_lt _ (by omega)
    have ht_len : (tPlusAt u₀ (j₀ % N) m₀ rev₀).length = N + 2 := by
      rw [tPlusAt_length _ _ _ _ (by rw [hu₀_len]; omega), hu₀_len]
    have hnot := not_XMoveAtZero_of_false (hnoX_TPlus u₀ hu₀ (j₀ % N) hlt_j m₀ hm₀ rev₀ (s1 % (N + 2)) hs1_mod)
    have hw0_eq : w₀ = rotPos (s1 % (N + 2)) (tPlusAt u₀ (j₀ % N) m₀ rev₀) := by
      rw [← hs1, ← ht_len, rotPos_mod]
    rw [hw0_eq] at hx0
    exact hnot ⟨q₀, hx0⟩
  have hshift_zero : ∀ u_base ∈ G0, ∀ c j₀ m₀ rev₀, j₀ ≤ N → m₀ ≤ N → ∀ w₀ q₀,
      CyclicEq w₀ (tPlusAt (u_base.map (fun x => (x + c) % N)) j₀ m₀ rev₀) → XMoveAtZero w₀ q₀ → False := by
    intro u_base hu_base c j₀ m₀ rev₀ hj₀ hm₀ w₀ q₀ hc0 hx0
    obtain ⟨v0, hv0G, hcv0⟩ := rotHeight_iter_closed N (by omega)
      (fun a ha => (hG0 a ha).2) (fun a ha x hx => (hG0 a ha).2 ▸ (hG0 a ha).1.mem_lt hx)
      hrotH u_base hu_base c
    rcases cyclicEq_symm hcv0 with ⟨k0, hk0⟩
    have hv0_len := (hG0 v0 hv0G).2
    rw [← hk0] at hc0
    obtain ⟨j', hj', htp⟩ := tPlusAt_rotPos_cyclicEq_gen v0 (by rw [hv0_len]; omega) k0 j₀ m₀
      (by rw [hv0_len]; exact hj₀) rev₀
    rw [hv0_len] at hj'
    exact hreduce_r0 v0 hv0G j' (Nat.le_of_lt hj') m₀ hm₀ rev₀ w₀ q₀ (cyclicEq_trans hc0 htp) hx0
  by_cases hleN : m + r ≤ N
  · have htr := (tPlusAt_rotHeight_gen u N hu_len hu_lt j m r (Nat.le_of_lt hj) hm rev).1 hleN
    rw [htr] at hcw
    exact hshift_zero u hu (r % N) j (m + r) rev (Nat.le_of_lt hj) hleN w q hcw hx
  · by_cases hgeN2 : N + 2 ≤ m + r
    · have ⟨_, htr⟩ := (tPlusAt_rotHeight_gen u N hu_len hu_lt j m r (Nat.le_of_lt hj) hm rev).2 hgeN2 hr
      rw [htr] at hcw
      exact hshift_zero u hu (r - 2) j (m + r - (N + 2)) rev (Nat.le_of_lt hj)
        (by omega : m + r - (N + 2) ≤ N) w q hcw hx
    · have hmr : m + r = N + 1 := by omega
      have htp_len : (tPlusAt u j m rev).length = N + 2 := by
        rw [tPlusAt_length _ _ _ _ (by rw [hu_len]; omega), hu_len]
      have hw_pw : IsPetalWord w := by
        have htp_pw : IsPetalWord (tPlusAt u j m rev) :=
          hu_pw.tPlusAt j m (by rw [hu_len]; omega) (by rw [hu_len]; exact hm) rev
        have hmap_pw : IsPetalWord ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2))) := by
          apply IsPetalWord.of_nodup_lt (by rw [List.length_map, htp_len]; exact by omega)
            (by rw [List.length_map, htp_len]; omega)
          · exact nodup_map_addMod (N + 2) (by omega) _ htp_pw.nodup (fun x hx => htp_len ▸ htp_pw.mem_lt hx) r
          · intro x hx
            rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
            rw [List.length_map, htp_len]
            exact Nat.mod_lt _ (by omega)
        exact (cyclicEq_symm hcw).isPetalWord hmap_pw
      have hw_len : w.length = N + 2 := by
        rw [cyclicEq_length hcw, List.length_map, htp_len]
      have hw_lt : ∀ x ∈ w, x < w.length := fun x hx => hw_pw.mem_lt hx
      rcases hx with ⟨_, _, m', w', hmw', hw'lt, h1, h2, hall, rfl⟩
      rw [hw_len] at hw'lt
      by_cases hm'_pos : 1 ≤ m'
      · obtain ⟨q', hxq'⟩ := xMoveAtZero_rotHeightInv_of_pos (by rw [hw_len]; omega) (by rw [hw_len]; omega)
          hw_lt m' w' hm'_pos hmw' (by rw [hw_len]; exact hw'lt) h1 h2 hall
        rw [hw_len] at hxq'
        have hr1 : r ≥ 1 := by omega
        have hcw' : CyclicEq (w.map (fun x => (x + (N + 2 - 1)) % (N + 2)))
            ((tPlusAt u j m rev).map (fun x => (x + (r - 1)) % (N + 2))) := by
          rcases hcw with ⟨s, hs⟩
          refine ⟨s, ?_⟩
          rw [← rotPos_map_gen, hs, List.map_map]
          apply List.map_congr_left
          intro x _
          dsimp [Function.comp]
          rw [Nat.mod_add_mod, show x + r + (N + 1) = (N + 2) + (x + (r - 1)) by omega, Nat.add_mod_left]
        have htr := (tPlusAt_rotHeight_gen u N hu_len hu_lt j m (r - 1) (Nat.le_of_lt hj) hm rev).1 (by omega)
        rw [htr] at hcw'
        exact hshift_zero u hu ((r - 1) % N) j (m + (r - 1)) rev (Nat.le_of_lt hj) (by omega) _ q' hcw' hxq'
      · by_cases hw'_ltN : w' + 2 < N + 2
        · have hx_w : XMoveAtZero w (w.map (swapMW m' w')) :=
            ⟨by rw [hw_len]; omega, by rw [hw_len]; omega, m', w', hmw', by rw [hw_len]; exact hw'lt, h1, h2, hall, rfl⟩
          obtain ⟨q', hxq'⟩ := xMoveAtZero_rotHeight_of_lt hw_lt hx_w
            ⟨m', w', hmw', by rw [hw_len]; exact hw'_ltN, h1, h2, hall⟩
          have hcw' : CyclicEq (rotHeight w) ((tPlusAt u j m rev).map (fun x => (x + (r + 1) % (N + 2)) % (N + 2))) := by
            rcases cyclicEq_symm hcw with ⟨k, hk⟩
            have hcw_s : CyclicEq (rotHeight w) (rotHeight ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)))) := by
              rw [← hk, rotHeight_rotPos]
              exact cyclicEq_symm ⟨k, rfl⟩
            have hrot_step : rotHeight ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2))) =
                (tPlusAt u j m rev).map (fun x => (x + (r + 1) % (N + 2)) % (N + 2)) := by
              have htp_len : (tPlusAt u j m rev).length = N + 2 := by
                rw [tPlusAt_length _ _ _ _ (by rw [hu_len]; omega), hu_len]
              exact rotHeight_map_addMod_gen _ (N + 2) r (by omega) htp_len
            rw [hrot_step] at hcw_s
            exact hcw_s
          by_cases hrN1 : r = N + 1
          · have hmod_back : (tPlusAt u j m rev).map (fun x => (x + (r + 1) % (N + 2)) % (N + 2)) = tPlusAt u j m rev := by
              have htp_pw := hu_pw.tPlusAt j m (by rw [hu_len]; omega) (by rw [hu_len]; exact hm) rev
              have htp_len : (tPlusAt u j m rev).length = N + 2 := by
                rw [tPlusAt_length _ _ _ _ (by rw [hu_len]; omega), hu_len]
              calc (tPlusAt u j m rev).map (fun x => (x + (r + 1) % (N + 2)) % (N + 2))
                  = (tPlusAt u j m rev).map id := by
                    apply List.map_congr_left
                    intro x hx
                    have hx_lt : x < N + 2 := htp_len ▸ htp_pw.mem_lt hx
                    dsimp
                    rw [hrN1, show N + 1 + 1 = N + 2 by omega, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hx_lt]
                _ = tPlusAt u j m rev := List.map_id _
            rw [hmod_back] at hcw'
            exact hreduce_r0 u hu j (Nat.le_of_lt hj) m hm rev (rotHeight w) q' hcw' hxq'
          · have hr1_lt : r + 1 < N + 2 := by omega
            have hmod_r1 : (fun x => (x + (r + 1) % (N + 2)) % (N + 2)) = (fun x => (x + (r + 1)) % (N + 2)) := by
              funext x; rw [Nat.mod_eq_of_lt hr1_lt]
            rw [hmod_r1] at hcw'
            have ⟨_, htr⟩ := (tPlusAt_rotHeight_gen u N hu_len hu_lt j m (r + 1) (Nat.le_of_lt hj) hm rev).2
              (by omega : N + 2 ≤ m + (r + 1)) hr1_lt
            rw [htr] at hcw'
            exact hshift_zero u hu (r + 1 - 2) j (m + (r + 1) - (N + 2)) rev (Nat.le_of_lt hj)
              (by omega) (rotHeight w) q' hcw' hxq'
        · -- m' = 0 and w' = N: pair {1, N} in pairsAtZero w contradicts NoModTMinus u
          have hm'_zero : m' = 0 := by omega
          have hw'_eq : w' = N := by omega
          rw [hm'_zero, hw'_eq] at h2
          rcases h2 with ⟨⟨a, b⟩, hab_mem, hab_sp⟩
          simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab_sp
          let u' := rotPos j u
          have hu'_len : u'.length = N := by rw [rotPos_length, hu_len]
          have hu'_lt : ∀ x ∈ u', x < N := fun x hx => hu_lt x (mem_rotPos_mem hx)
          have hnoMod_u : NoModTMinus u :=
            noModTMinus_of_G0 (by omega) (fun d hd => (hG0 d hd).2)
              (fun d hd x hx => (hG0 d hd).2 ▸ (hG0 d hd).1.mem_lt hx) hrotH hnoTm hu
          have hnoMod_u' := noModTMinus_rotPos hnoMod_u j
          let u_r := u'.map (fun x => (x + (N - m)) % N)
          have hu_r_len : u_r.length = N := by simp [u_r, hu'_len]
          have hnoMod_u_r : NoModTMinus u_r := by
            have := noModTMinus_map_addMod (by omega : 0 < u'.length) (fun x hx => hu'_len ▸ hu'_lt x hx) hnoMod_u' (N - m)
            simpa [hu'_len] using this
          let z := (if rev then [0, N + 1] else [N + 1, 0]) ++ u_r.map (fun x => x + 1)
          have hz_len : z.length = N + 2 := by cases rev <;> simp [z, hu_r_len] <;> omega
          have hcyc_z : CyclicEq w z := by
            have h1' := tPlusAt_cyclicEq_zero u j m (by rw [hu_len]; exact Nat.le_of_lt hj) rev
            have h2' : CyclicEq ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)))
                ((tPlusAt u' 0 m rev).map (fun x => (x + r) % (N + 2))) := by
              rcases h1' with ⟨k0, hk0⟩
              exact ⟨k0, by rw [← rotPos_map_gen, hk0]⟩
            rw [tPlusAt_wrap_eq u' N m r rev hu'_lt hm hmr] at h2'
            have hu_r_map : u_r.map (fun x => x + 1) = u'.map (fun x => (x + (N - m)) % N + 1) := by
              simp [u_r, List.map_map]
            change CyclicEq w ((if rev then [0, N + 1] else [N + 1, 0]) ++ u_r.map (fun x => x + 1))
            rw [hu_r_map]
            exact cyclicEq_trans hcw h2'
          rcases cyclicEq_symm hcyc_z with ⟨s, hs⟩
          obtain ⟨idx, hidx_lt, hwa, hwb⟩ := mem_pairsAtZero_idx hab_mem
          have hpos_z : 0 < z.length := by rw [hz_len]; omega
          have hw_eq_rot : w = rotPos s z := hs.symm
          rw [hw_eq_rot] at hwa hwb hidx_lt
          have hidx_len : idx < (rotPos s z).length := by omega
          have hidx1_len : idx + 1 < (rotPos s z).length := hidx_lt
          have hza_get := List.getElem?_eq_getElem hidx_len
          have hzb_get := List.getElem?_eq_getElem hidx1_len
          rw [hwa] at hza_get
          rw [hwb] at hzb_get
          injection hza_get with hza_eq
          injection hzb_get with hzb_eq
          rw [rotPos_getElem hpos_z s idx hidx_len] at hza_eq
          rw [rotPos_getElem hpos_z s (idx + 1) hidx1_len] at hzb_eq
          let i' := (idx + s) % (N + 2)
          have hi'_lt : i' < N + 2 := Nat.mod_lt _ (by omega)
          have hi'1_lt : (i' + 1) % (N + 2) < N + 2 := Nat.mod_lt _ (by omega)
          have hi'_eq_z : (idx + s) % z.length = i' := by rw [hz_len]
          have hi'1_eq_z : (idx + 1 + s) % z.length = (i' + 1) % (N + 2) := by
            rw [hz_len]
            unfold i'
            rw [Nat.add_mod ((idx + s) % (N + 2)) 1 (N + 2), Nat.mod_mod, ← Nat.add_mod,
                show idx + 1 + s = idx + s + 1 by omega]
          have hza' : z[i']'(by rw [hz_len]; exact hi'_lt) = a := by
            rw [← getElem_congr_idx hi'_eq_z (Nat.mod_lt _ hpos_z)]
            exact hza_eq.symm
          have hzb' : z[(i' + 1) % (N + 2)]'(by rw [hz_len]; exact hi'1_lt) = b := by
            rw [← getElem_congr_idx hi'1_eq_z (Nat.mod_lt _ hpos_z)]
            exact hzb_eq.symm
          have ha_not : a ≠ 0 ∧ a ≠ N + 1 := by rcases hab_sp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hb_not : b ≠ 0 ∧ b ≠ N + 1 := by rcases hab_sp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hi'_ge2 : 2 ≤ i' := by
            by_cases hlt2 : 2 ≤ i'
            · exact hlt2
            · exfalso
              have hi'_01 : i' = 0 ∨ i' = 1 := by omega
              rcases hi'_01 with h0 | h1
              · rw [getElem_congr_idx h0 (by rw [hz_len]; exact hi'_lt)] at hza'
                have hz0 : z[0]'(by rw [hz_len]; omega) = if rev then 0 else N + 1 := by
                  unfold z; cases rev <;> rfl
                rw [hz0] at hza'
                cases rev <;> simp at hza' <;> omega
              · rw [getElem_congr_idx h1 (by rw [hz_len]; exact hi'_lt)] at hza'
                have hz1 : z[1]'(by rw [hz_len]; omega) = if rev then N + 1 else 0 := by
                  unfold z; cases rev <;> rfl
                rw [hz1] at hza'
                cases rev <;> simp at hza' <;> omega
          have hi'_leN : i' ≤ N := by
            by_cases hgtN : i' ≤ N
            · exact hgtN
            · exfalso
              have h0mod : (i' + 1) % (N + 2) = 0 := by
                rw [show i' = N + 1 by omega, show N + 1 + 1 = N + 2 by omega, Nat.mod_self]
              rw [getElem_congr_idx h0mod (by rw [hz_len]; exact hi'1_lt)] at hzb'
              have hz0 : z[0]'(by rw [hz_len]; omega) = if rev then 0 else N + 1 := by
                unfold z; cases rev <;> rfl
              rw [hz0] at hzb'
              cases rev <;> simp at hzb' <;> omega
          let t := i' - 2
          have htN : t + 1 < N := by omega
          have ht_len : t < u_r.length := by rw [hu_r_len]; omega
          have ht1_len : t + 1 < u_r.length := by rw [hu_r_len]; omega
          have hdrop : z = (if rev then 0 else N + 1) :: (if rev then N + 1 else 0) :: u_r.map (fun x => x + 1) := by
            unfold z; cases rev <;> rfl
          have hu_t : u_r[t]'ht_len + 1 = a := by
            have h1' : z[i']'(by rw [hz_len]; exact hi'_lt) = u_r[t]'ht_len + 1 := by
              simp only [hdrop]
              exact getElem_cons2_map_at (by omega : i' = t + 2) ht_len _
            exact h1'.symm.trans hza'
          have hu_t1 : u_r[t + 1]'ht1_len + 1 = b := by
            have hi'1_mod : (i' + 1) % (N + 2) = t + 3 := by
              rw [Nat.mod_eq_of_lt (by omega : i' + 1 < N + 2)]; omega
            have h1' : z[(i' + 1) % (N + 2)]'(by rw [hz_len]; exact hi'1_lt) = u_r[t + 1]'ht1_len + 1 := by
              simp only [hdrop]
              exact getElem_cons2_map_at hi'1_mod ht1_len _
            exact h1'.symm.trans hzb'
          have hnoMod_t := hnoMod_u_r t ht_len
          dsimp at hnoMod_t
          have hx1_eq : u_r[(t + 1) % u_r.length]'(Nat.mod_lt _ (by rw [hu_r_len]; omega)) = u_r[t + 1]'ht1_len :=
            getElem_congr_idx (by rw [hu_r_len, Nat.mod_eq_of_lt htN]) _
          rcases hab_sp with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · have h0 : u_r[t]'ht_len = 0 := by omega
            have hN1 : u_r[t + 1]'ht1_len = N - 1 := by omega
            have hmodN : (N - 1 + 1) % N = 0 := by rw [show N - 1 + 1 = N by omega, Nat.mod_self]
            exact hnoMod_t.2 (by rw [hx1_eq, hN1, h0, hu_r_len, hmodN])
          · have hN1 : u_r[t]'ht_len = N - 1 := by omega
            have h0 : u_r[t + 1]'ht1_len = 0 := by omega
            have hmodN : (N - 1 + 1) % N = 0 := by rw [show N - 1 + 1 = N by omega, Nat.mod_self]
            exact hnoMod_t.1 (by rw [hx1_eq, hN1, h0, hu_r_len, hmodN])

theorem super_rigid_locks_auto
    (N : Nat) (hodd : N % 2 = 1) (hN : N ≥ 5) (G0 : List Word)
    (hG0 : ∀ u ∈ G0, IsPetalWord u ∧ u.length = N)
    (_hrotPos : ∀ u ∈ G0, ∃ v ∈ G0, CyclicEq (rotPos 1 u) v)
    (hrotH : ∀ u ∈ G0, ∃ v ∈ G0, CyclicEq (rotHeight u) v)
    (hsym : ∀ u ∈ G0, ∃ v ∈ G0, CyclicEq (symWord u) v)
    (hnoTm : ∀ u ∈ G0, ∀ k < N, hasTMinusHeadB (rotPos k u) = false)
    (hnoX0 : ∀ u ∈ G0, ∀ k < N, hasXMoveAtZeroB (rotPos k u) = false)
    (hnoX_TPlus : ∀ u ∈ G0, ∀ j < N, ∀ m ≤ N, ∀ rev : Bool, ∀ s < N + 2,
      hasXMoveAtZeroB (rotPos s (tPlusAt u j m rev)) = false)
    {p q : Word} (hp : p ∈ G0) (hq : q.length < N) :
    ¬ ReachableBounded (N + 2) p q := by
  intro hreach
  let Inv : Word → Prop := fun w => InOrbit G0 w ∨ InTPlusOrbit G0 N w
  have hinv_len : ∀ w, Inv w → w.length = N ∨ w.length = N + 2 := by
    rintro w (⟨u, hu, hc⟩ | ⟨u, hu, j, hj, m, hm, rev, r, _, hc⟩)
    · left; rw [cyclicEq_length hc, (hG0 u hu).2]
    · right; rw [cyclicEq_length hc, List.length_map, tPlusAt_length u j m rev (by rw [(hG0 u hu).2]; omega), (hG0 u hu).2]
  have hinv : ∀ w v, Inv w → v.length ≤ N + 2 → StepM w v → Inv v := by
    intro w v hw hvlen hstep
    rcases hw with ⟨u, hu, hc⟩ | ⟨u, hu, j, hj, m, hm, rev, r, hr, hc⟩
    · have hu_len := (hG0 u hu).2
      have hw_len : w.length = N := by rw [cyclicEq_length hc, hu_len]
      cases hstep with
      | cyclic hc_step =>
        rcases hc_step with ⟨k, rfl⟩
        exact Or.inl ⟨u, hu, cyclicEq_trans (cyclicEq_symm ⟨k, rfl⟩) hc⟩
      | rot =>
        obtain ⟨u1, hu1G, hcu1⟩ := hrotH u hu
        have hcr : CyclicEq (rotHeight w) (rotHeight u) := by
          rcases cyclicEq_symm hc with ⟨k, hk⟩
          rw [← hk, rotHeight_rotPos]
          exact cyclicEq_symm ⟨k, rfl⟩
        exact Or.inl ⟨u1, hu1G, cyclicEq_trans hcr hcu1⟩
      | sym =>
        obtain ⟨u1, hu1G, hcu1⟩ := hsym u hu
        have hcs : CyclicEq (symWord w) (symWord u) := by
          rcases cyclicEq_symm hc with ⟨k, hk⟩
          rw [← hk]
          exact symWord_rotPos k u
        exact Or.inl ⟨u1, hu1G, cyclicEq_trans hcs hcu1⟩
      | tPlus ht =>
        rcases ht with ⟨j0, m0, rev0, hj0, hm0, rfl⟩
        rw [hw_len] at hj0 hm0
        rcases cyclicEq_symm hc with ⟨k, hk⟩
        rw [← hk]
        obtain ⟨j', hj', htp⟩ := tPlusAt_rotPos_cyclicEq_gen u (by rw [hu_len]; omega) k j0 m0
          (by rw [hu_len]; exact hj0) rev0
        rw [hu_len] at hj'
        refine Or.inr ⟨u, hu, j', hj', m0, hm0, rev0, 0, by omega, ?_⟩
        have hmod0 : (tPlusAt u j' m0 rev0).map (fun x => (x + 0) % (N + 2)) = tPlusAt u j' m0 rev0 := by
          have htp_pw : IsPetalWord (tPlusAt u j' m0 rev0) :=
            (hG0 u hu).1.tPlusAt j' m0 (by rw [hu_len]; omega) (by rw [hu_len]; exact hm0) rev0
          have htp_len : (tPlusAt u j' m0 rev0).length = N + 2 := by
            rw [tPlusAt_length _ _ _ _ (by rw [hu_len]; omega), hu_len]
          calc (tPlusAt u j' m0 rev0).map (fun x => (x + 0) % (N + 2))
              = (tPlusAt u j' m0 rev0).map id := by
                apply List.map_congr_left
                intro x hx
                have hlt_x : x < N + 2 := htp_len ▸ htp_pw.mem_lt hx
                simp [Nat.mod_eq_of_lt hlt_x]
            _ = tPlusAt u j' m0 rev0 := List.map_id _
        rw [hmod0]
        exact htp
      | tMinus htm =>
        rcases cyclicEq_symm hc with ⟨k, hk⟩
        have hnot := not_TMinusAtHead_of_false (hnoTm u hu (k % N) (Nat.mod_lt _ (by omega)))
        have hwk : w = rotPos (k % N) u := by rw [← hk, ← hu_len, rotPos_mod]
        rw [hwk] at htm
        exact False.elim (hnot ⟨v, htm⟩)
      | xMove hx =>
        rcases cyclicEq_symm hc with ⟨k, hk⟩
        have hnot := not_XMoveAtZero_of_false (hnoX0 u hu (k % N) (Nat.mod_lt _ (by omega)))
        have hwk : w = rotPos (k % N) u := by rw [← hk, ← hu_len, rotPos_mod]
        rw [hwk] at hx
        exact False.elim (hnot ⟨v, hx⟩)
    · have hu_len := (hG0 u hu).2
      have hu_lt : ∀ x ∈ u, x < N := fun x hx => hu_len ▸ (hG0 u hu).1.mem_lt hx
      have htp_pw : IsPetalWord (tPlusAt u j m rev) :=
        (hG0 u hu).1.tPlusAt j m (by rw [hu_len]; omega) (by rw [hu_len]; exact hm) rev
      have htp_len : (tPlusAt u j m rev).length = N + 2 := by
        rw [tPlusAt_length _ _ _ _ (by rw [hu_len]; omega), hu_len]
      have htp_lt : ∀ x ∈ tPlusAt u j m rev, x < N + 2 := fun x hx => htp_len ▸ htp_pw.mem_lt hx
      have hw_len : w.length = N + 2 := by rw [cyclicEq_length hc, List.length_map, htp_len]
      cases hstep with
      | cyclic hc_step =>
        rcases hc_step with ⟨k, rfl⟩
        exact Or.inr ⟨u, hu, j, hj, m, hm, rev, r, hr, cyclicEq_trans (cyclicEq_symm ⟨k, rfl⟩) hc⟩
      | rot =>
        have hcr : CyclicEq (rotHeight w) (rotHeight ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)))) := by
          rcases cyclicEq_symm hc with ⟨k, hk⟩
          rw [← hk, rotHeight_rotPos]
          exact cyclicEq_symm ⟨k, rfl⟩
        have hrot_eq : rotHeight ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2))) =
            (tPlusAt u j m rev).map (fun x => (x + (r + 1) % (N + 2)) % (N + 2)) :=
          rotHeight_map_addMod_gen _ (N + 2) r (by omega) htp_len
        rw [hrot_eq] at hcr
        exact Or.inr ⟨u, hu, j, hj, m, hm, rev, (r + 1) % (N + 2), Nat.mod_lt _ (by omega), hcr⟩
      | sym =>
        have hcs : CyclicEq (symWord w) (symWord ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)))) := by
          rcases cyclicEq_symm hc with ⟨k, hk⟩
          rw [← hk]
          exact symWord_rotPos k ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2)))
        let r' := (N + 2 - r % (N + 2)) % (N + 2)
        have hsym_eq : symWord ((tPlusAt u j m rev).map (fun x => (x + r) % (N + 2))) =
            (tPlusAt (symWord u) (N - j) (N - m) rev).map (fun x => (x + r') % (N + 2)) := by
          rw [symWord_addMod_eq _ (N + 2) r (by omega) htp_len htp_lt,
              symWord_tPlusAt_gen u N j m rev hu_len hu_lt (Nat.le_of_lt hj) hm]
        rw [hsym_eq] at hcs
        obtain ⟨u', hu'G, hcu'⟩ := hsym u hu
        rcases cyclicEq_symm hcu' with ⟨k', hk'⟩
        have hu'_len := (hG0 u' hu'G).2
        rw [← hk'] at hcs
        obtain ⟨j', hj', htp⟩ := tPlusAt_rotPos_cyclicEq_gen u' (by rw [hu'_len]; omega) k' (N - j) (N - m)
          (by rw [hu'_len]; omega) rev
        rw [hu'_len] at hj'
        have htp_map : CyclicEq ((tPlusAt (rotPos k' u') (N - j) (N - m) rev).map (fun x => (x + r') % (N + 2)))
            ((tPlusAt u' j' (N - m) rev).map (fun x => (x + r') % (N + 2))) := by
          rcases htp with ⟨s, hs⟩
          exact ⟨s, by rw [← rotPos_map_gen, hs]⟩
        exact Or.inr ⟨u', hu'G, j', hj', N - m, by omega, rev, r', Nat.mod_lt _ (by omega), cyclicEq_trans hcs htp_map⟩
      | tPlus ht =>
        rcases ht with ⟨j0, m0, rev0, hj0, _, rfl⟩
        rw [tPlusAt_length _ _ _ _ hj0, hw_len] at hvlen
        omega
      | tMinus htm =>
        exact Or.inl (tMinus_after_tPlus_in_orbit hN hG0 hrotH hnoTm hu j (Nat.le_of_lt hj) m hm rev r hr hc htm)
      | xMove hx =>
        exact False.elim (xMove_after_tPlus_reduces hodd hN hG0 hrotH hnoTm hnoX_TPlus hu j hj m hm rev r hr hc hx)
  have hqInv : Inv q := closed_set_unreachable Inv hinv (Or.inl ⟨p, hp, cyclicEq_refl p⟩) hreach
  rcases hinv_len q hqInv with hq0 | hq2 <;> omega

end HardPetal
