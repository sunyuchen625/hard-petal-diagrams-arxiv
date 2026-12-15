import HardPetal.InsertionPeak
import HardPetal.LinearFamily

namespace HardPetal

/-- Height-only complementation: keeps traversal order and reflects heights `x ↦ N - 1 - x`.
    Geometrically this yields the mirror petal diagram. -/
def compWord (p : Word) : Word :=
  p.map (fun x => p.length - 1 - x)

@[simp] theorem compWord_length (p : Word) : (compWord p).length = p.length := by
  simp [compWord]

theorem IsPetalWord.compWord {p : Word} (hp : IsPetalWord p) :
    IsPetalWord (HardPetal.compWord p) := by
  have hlen : (HardPetal.compWord p).length = p.length := compWord_length p
  apply IsPetalWord.of_nodup_lt (by rw [hlen]; exact hp.1) (by rw [hlen]; exact hp.2.1)
  · unfold HardPetal.compWord
    apply nodup_map_lt_gen p.length p hp.nodup (fun x hx => hp.mem_lt hx)
    intro x y hx hy hxy
    omega
  · intro z hz
    unfold HardPetal.compWord at hz
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxlt := hp.mem_lt hx
    rw [hlen]
    omega

theorem compWord_compWord {p : Word} (hp : IsPetalWord p) :
    compWord (compWord p) = p := by
  unfold compWord
  rw [List.length_map, List.map_map]
  calc
    p.map ((fun x => p.length - 1 - x) ∘ fun x => p.length - 1 - x) = p.map id := by
      apply List.map_congr_left
      intro x hx
      have hxlt := hp.mem_lt hx
      dsimp [Function.comp]
      omega
    _ = p := List.map_id p

theorem compWord_rotPos (k : Nat) (p : Word) :
    compWord (rotPos k p) = rotPos k (compWord p) := by
  unfold compWord rotPos
  rw [List.length_map]
  split
  · rfl
  · simp only [List.length_append, List.length_drop, List.length_take]
    have hlen : p.length - k % p.length + min (k % p.length) p.length = p.length := by
      have hlt : k % p.length < p.length := Nat.mod_lt k (Nat.pos_of_ne_zero ‹_›)
      omega
    rw [hlen, List.map_append, List.map_drop, List.map_take]

theorem compWord_cyclicEq {p q : Word} (hc : CyclicEq p q) :
    CyclicEq (compWord p) (compWord q) := by
  rcases hc with ⟨k, rfl⟩
  exact ⟨k, (compWord_rotPos k p).symm⟩

theorem compWord_symWord (p : Word) :
    compWord (symWord p) = symWord (compWord p) := by
  unfold compWord symWord
  simp [List.map_reverse, List.map_map]

private def rotHeightN : Nat → Word → Word
  | 0, p => p
  | k + 1, p => rotHeight (rotHeightN k p)

private theorem rotHeightN_map {p : Word} (hlt : ∀ x ∈ p, x < p.length) (k : Nat) :
    rotHeightN k p = p.map (fun x => (x + k) % p.length) := by
  induction k with
  | zero =>
    simp only [rotHeightN, Nat.add_zero]
    calc
      p = p.map id := (List.map_id p).symm
      _ = p.map (fun x => x % p.length) := by
        apply List.map_congr_left
        intro x hx
        exact (Nat.mod_eq_of_lt (hlt x hx)).symm
  | succ k ih =>
    rw [rotHeightN, ih]
    unfold rotHeight
    rw [List.length_map, List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp [Function.comp]
    rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem rotHeightN_reachable {B : Nat} {p : Word} (hp : p.length ≤ B) (k : Nat) :
    ReachableBounded B p (rotHeightN k p) := by
  induction k with
  | zero => exact .refl p hp
  | succ k ih =>
    have hlen : (rotHeightN k p).length = p.length := by
      clear ih hp
      induction k with
      | zero => rfl
      | succ m ihm => simp [rotHeightN, rotHeight_length, ihm]
    exact ih.trans (.step _ _ _ (by omega) .rot (.refl _ (by simp [rotHeight_length]; omega)))

private theorem compWord_rotHeight_eq {p : Word} (hp : IsPetalWord p) :
    compWord (rotHeight p) = rotHeightN (p.length - 1) (compWord p) := by
  have hcp := hp.compWord
  rw [rotHeightN_map (fun x hx => hcp.mem_lt hx)]
  unfold compWord rotHeight
  rw [List.length_map, List.length_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x hx
  have hxlt := hp.mem_lt hx
  have hpos := hp.2.1
  dsimp [Function.comp]
  by_cases h1 : x + 1 < p.length
  · rw [Nat.mod_eq_of_lt h1]
    have h2 : p.length - 1 - x + (p.length - 1) = p.length + (p.length - 2 - x) := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hxlast : x + 1 = p.length := by omega
    rw [hxlast, Nat.mod_self, Nat.sub_zero]
    have h2 : p.length - 1 - x + (p.length - 1) = p.length - 1 := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]

private theorem compWord_tMinus {p q : Word} (hp : IsPetalWord p) (htm : TMinusAtHead p q) :
    TMinusAtHead (compWord p) (compWord q) := by
  rcases htm with ⟨a, b, rest, rfl, hab, rfl⟩
  have hnd : (a :: b :: rest).Nodup := hp.nodup
  have ha_lt : a < (a :: b :: rest).length := hp.mem_lt (by simp)
  have hb_lt : b < (a :: b :: rest).length := hp.mem_lt (by simp)
  refine ⟨(a :: b :: rest).length - 1 - a, (a :: b :: rest).length - 1 - b,
    rest.map (fun x => (a :: b :: rest).length - 1 - x), ?_, ?_, ?_⟩
  · simp [compWord]
  · rcases hab with h1 | h1
    · right; omega
    · left; omega
  · unfold compWord
    simp only [List.length_map, List.length_cons, List.map_map]
    apply List.map_congr_left
    intro x hx
    have hx_lt : x < rest.length + 2 := by
      simpa [List.length_cons] using hp.mem_lt (by simp [hx])
    have hx_ne_a : x ≠ a := by
      intro h; subst h
      exact (List.nodup_cons.mp hnd).1 (by simp [hx])
    have hx_ne_b : x ≠ b := by
      intro h; subst h
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hx
    dsimp [Function.comp]
    split <;> split <;> omega

private theorem compWord_tPlus {p q : Word} (hp : IsPetalWord p) (htp : TPlusStep p q) :
    TPlusStep (compWord p) (compWord q) := by
  rcases htp with ⟨j, m, rev, hj, hm, rfl⟩
  refine ⟨j, p.length - m, !rev, by simpa using hj, by simp, ?_⟩
  have hlen : (tPlusAt p j m rev).length = p.length + 2 := tPlusAt_length p j m rev hj
  change (tPlusAt p j m rev).map (fun x => (tPlusAt p j m rev).length - 1 - x) =
    tPlusAt (compWord p) j (p.length - m) (!rev)
  rw [hlen]
  unfold compWord tPlusAt
  simp only [List.map_append, List.map_take, List.map_drop, List.map_map]
  have hg : p.map ((fun x => p.length + 2 - 1 - x) ∘ gShift m) =
      p.map (gShift (p.length - m) ∘ fun x => p.length - 1 - x) := by
    apply List.map_congr_left
    intro x hx
    have hxlt := hp.mem_lt hx
    dsimp [Function.comp, gShift]
    split <;> split <;> omega
  rw [hg]
  congr 2
  cases rev <;> simp <;> omega

private theorem pairsAdj_map_comp (f : Nat → Nat) (l : Word) :
    pairsAdj (l.map f) = (pairsAdj l).map (fun uv => (f uv.1, f uv.2)) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [List.map_cons, pairsAdj, List.cons.injEq, true_and]
    exact pairsAdj_map_comp f rest

private theorem pairsAtZero_map_comp (f : Nat → Nat) (p : Word) :
    pairsAtZero (p.map f) = (pairsAtZero p).map (fun uv => (f uv.1, f uv.2)) := by
  cases p with
  | nil => rfl
  | cons _ rest => exact pairsAdj_map_comp f rest

private theorem mem_pairsAdj_in {l : Word} {uv : Nat × Nat} (h : uv ∈ pairsAdj l) :
    uv.1 ∈ l ∧ uv.2 ∈ l := by
  match l with
  | [] => simp [pairsAdj] at h
  | [_] => simp [pairsAdj] at h
  | a :: b :: rest =>
    simp only [pairsAdj, List.mem_cons] at h
    rcases h with rfl | h'
    · exact ⟨by simp, by simp⟩
    · obtain ⟨h1, h2⟩ := mem_pairsAdj_in h'
      exact ⟨by simp [h1], by simp [h2]⟩

private theorem mem_pairsAtZero_in {p : Word} {uv : Nat × Nat} (h : uv ∈ pairsAtZero p) :
    uv.1 ∈ p ∧ uv.2 ∈ p := by
  cases p with
  | nil => simp [pairsAtZero] at h
  | cons _ rest =>
    obtain ⟨h1, h2⟩ := mem_pairsAdj_in h
    exact ⟨by simp [h1], by simp [h2]⟩

private theorem compWord_xMove {p q : Word} (hp : IsPetalWord p) (hx : XMoveAtZero p q) :
    XMoveAtZero (compWord p) (compWord q) := by
  rcases hx with ⟨hodd, hge, m, w, hmw, hwN, ⟨⟨u1, v1⟩, hmem1, hsp1⟩,
    ⟨⟨u2, v2⟩, hmem2, hsp2⟩, hall, rfl⟩
  let N := p.length
  let m' := N - 2 - w
  let w' := N - 2 - m
  have hcomp_pairs : pairsAtZero (compWord p) =
      (pairsAtZero p).map (fun uv => (N - 1 - uv.1, N - 1 - uv.2)) :=
    pairsAtZero_map_comp (fun x => N - 1 - x) p
  refine ⟨by simpa using hodd, by simpa using hge, m', w', by omega, by simp [w']; omega, ?_, ?_, ?_, ?_⟩
  · refine ⟨(N - 1 - u1, N - 1 - v1), ?_, ?_⟩
    · rw [hcomp_pairs]; exact List.mem_map.mpr ⟨(u1, v1), hmem1, rfl⟩
    · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp1 ⊢
      omega
  · refine ⟨(N - 1 - u2, N - 1 - v2), ?_, ?_⟩
    · rw [hcomp_pairs]; exact List.mem_map.mpr ⟨(u2, v2), hmem2, rfl⟩
    · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp2 ⊢
      omega
  · intro uv huv
    rw [hcomp_pairs, List.mem_map] at huv
    rcases huv with ⟨⟨a, b⟩, hab, rfl⟩
    have ⟨ha_mem, hb_mem⟩ := mem_pairsAtZero_in hab
    have ha_lt : a < N := hp.mem_lt ha_mem
    have hb_lt : b < N := hp.mem_lt hb_mem
    have hval := hall (a, b) hab
    simp only [validOtherPair, samePair, Bool.or_eq_true, Bool.and_eq_true,
      ← Bool.decide_and, beq_iff_eq, decide_eq_decide, decide_eq_true_eq] at hval ⊢
    dsimp only [m', w', N] at *
    omega
  · unfold compWord
    simp only [List.length_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    have hx_lt : x < N := hp.mem_lt hx
    dsimp [Function.comp, swapMW, m', w']
    repeat' first | split | omega

theorem compWord_reachableBounded_mp {B : Nat} {p q : Word}
    (hp : IsPetalWord p) (h : ReachableBounded B p q) :
    ReachableBounded B (compWord p) (compWord q) := by
  induction h with
  | refl p hle => exact .refl (compWord p) (by simpa using hle)
  | step p r q hle hm _ ih =>
    have hr := hm.preserves_isPetalWord hp
    have tail := ih hr
    have hle' : (compWord p).length ≤ B := by simpa using hle
    cases hm with
    | cyclic hc => exact .step _ _ _ hle' (.cyclic (compWord_cyclicEq hc)) tail
    | rot =>
      rw [compWord_rotHeight_eq hp] at tail
      exact (rotHeightN_reachable hle' (p.length - 1)).trans tail
    | sym =>
      rw [compWord_symWord] at tail
      exact .step _ _ _ hle' .sym tail
    | tPlus htp => exact .step _ _ _ hle' (.tPlus (compWord_tPlus hp htp)) tail
    | tMinus htm => exact .step _ _ _ hle' (.tMinus (compWord_tMinus hp htm)) tail
    | xMove hx => exact .step _ _ _ hle' (.xMove (compWord_xMove hp hx)) tail

/-- Height-only complementation is a cap-preserving equivalence on bounded reachability
    between petal words. -/
theorem compWord_reachableBounded_iff {B : Nat} {p q : Word}
    (hp : IsPetalWord p) (hq : IsPetalWord q) :
    ReachableBounded B p q ↔ ReachableBounded B (compWord p) (compWord q) := by
  constructor
  · exact compWord_reachableBounded_mp hp
  · intro h
    have hback := compWord_reachableBounded_mp hp.compWord h
    rwa [compWord_compWord hp, compWord_compWord hq] at hback

/-- Height-only complementation preserves exact least peak for any target petal number. -/
theorem compWord_hasLeastPeak {n H : Nat} {p : Word} (hp : IsPetalWord p) :
    HasLeastPeak n p H ↔ HasLeastPeak n (compWord p) H := by
  have heq (B : Nat) :
      (∃ q : Word, q.length = n ∧ ReachableBounded B p q) ↔
      (∃ q' : Word, q'.length = n ∧ ReachableBounded B (compWord p) q') := by
    constructor
    · rintro ⟨q, hq, hpath⟩
      exact ⟨compWord q, by simpa using hq, compWord_reachableBounded_mp hp hpath⟩
    · rintro ⟨q', hq', hpath'⟩
      have hback := compWord_reachableBounded_mp hp.compWord hpath'
      rw [compWord_compWord hp] at hback
      exact ⟨compWord q', by simpa using hq', hback⟩
  unfold HasLeastPeak
  constructor <;> intro h B
  · rw [← heq B]; exact h B
  · rw [heq B]; exact h B

/-- Height-only complementation preserves excess. -/
theorem compWord_hasExcess {n e : Nat} {p : Word} (hp : IsPetalWord p) :
    HasExcess n p e ↔ HasExcess n (compWord p) e := by
  unfold HasExcess
  rw [compWord_length]
  exact compWord_hasLeastPeak hp

/-- Height-only complementation also preserves first-decrease bounds (reachability to any strictly
    shorter word under a fixed cap). -/
theorem compWord_no_shorter_iff {B : Nat} {p : Word} (hp : IsPetalWord p) :
    (∀ q : Word, q.length < p.length → ¬ ReachableBounded B p q) ↔
    (∀ q' : Word, q'.length < (compWord p).length → ¬ ReachableBounded B (compWord p) q') := by
  rw [compWord_length]
  constructor
  · intro h q' hlt hpath
    have hback := compWord_reachableBounded_mp hp.compWord hpath
    rw [compWord_compWord hp] at hback
    exact h (compWord q') (by simpa using hlt) hback
  · intro h q hlt hpath
    exact h (compWord q) (by simpa using hlt) (compWord_reachableBounded_mp hp hpath)

/-- Mirror doubling words `compWord (linearWord m)` inherit the exact first-decrease obstruction
    of `linearWord m` (`L_{2m+1}` for every `m ≥ 3`). -/
theorem mirror_linearWord_hard_all (m : Nat) (hm : m ≥ 3) :
    ∀ q : Word, q.length < (compWord (linearWord m)).length →
      ¬ ReachableBounded (2 * m + 1) (compWord (linearWord m)) q := by
  rw [← compWord_no_shorter_iff (linearWord_isPetalWord m)]
  intro q hlt
  have hlen : (linearWord m).length = 2 * m + 1 := linearWord_length m
  exact linearWord_hard_all m (by omega) q (by omega)

end HardPetal
