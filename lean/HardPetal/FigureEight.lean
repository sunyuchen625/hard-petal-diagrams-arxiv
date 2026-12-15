import HardPetal.InsertionPeak
import HardPetal.PathComposition

namespace HardPetal

namespace FigureEight

def f : Word := [0,4,8,1,5,7,2,6,3]
def f₁ : Word := [0,4,8,1,5,7,9,10,2,6,3]
def start : Word := [0,4,8,1,5,7,9,12,2,6,10,11,3]
def target : Word := [0,2,4,1,6,3,5]

theorem first_step : TPlusStep f f₁ :=
  ⟨6, 9, false, by decide, by decide, rfl⟩

private theorem second_insertion : TPlusStep f₁ start :=
  ⟨10, 10, false, by decide, by decide, rfl⟩

theorem one_insertion_reduction : ReachableWithInsertions 13 1 start target := by
  let u : Word := [0,4,6,1,8,10,2,5,7,9,3]
  refine .insert (u := u) (v := tPlusAt u 3 7 true) (by decide) ?_
    ⟨3, 7, true, by decide, by decide, rfl⟩ (.finish (by decide) ?_)
  · exact .of_transcript [.cyc 2, .xMove 6 9, .cyc 2, .tMinus, .cyc 7] (by decide)
  · exact .of_transcript
      [.cyc 4, .xMove 5 8, .cyc 10, .tMinus, .cyc 9, .xMove 1 4,
       .cyc 8, .tMinus, .cyc 3, .tMinus, .cyc 6, .rot, .rot, .rot, .cyc 2] (by decide)

theorem bounded_reduction : ReachableBounded 13 start target := one_insertion_reduction.bounded

theorem f₁_two_insertions : ReachableWithInsertions 13 2 f₁ target :=
  .insert (by decide) (.refl _) second_insertion one_insertion_reduction

theorem f_three_insertions : ReachableWithInsertions 13 3 f target :=
  .insert (by decide) (.refl _) first_step f₁_two_insertions

theorem f_reduces : ReachableBounded 13 f target := f_three_insertions.bounded

inductive Row | A | C | D | B | F | G | E
  deriving DecidableEq, Repr

def Row.rep : Row → Word
  | .A => [0,1,5,9,12,2,4,6,10,3,7,11,8]
  | .C => [0,1,4,6,10,3,7,11,8,12,2,5,9]
  | .D => [0,1,5,7,10,2,4,6,11,8,12,3,9]
  | .B => [0,1,3,5,9,2,6,10,7,4,8]
  | .F => [0,1,4,8,3,5,9,2,6,10,7]
  | .G => [0,2,4,7,10,1,8,3,5,9,6]
  | .E => [0,2,6,1,7,4,8,3,5]

def Row.exchanges : Row → List Row
  | .A => [.C, .D]
  | .C | .D => [.A]
  | _ => []

def Row.deletions : Row → List Row
  | .A => [.B]
  | .C => [.F]
  | .D => [.G]
  | .B | .F => [.E]
  | _ => []

def fromZero (p : Word) := rotPos (p.idxOf 0) p

/-- Distinct zero-initial words obtained by height shifts and simultaneous reflection. -/
def dihedralMembers (p : Word) : List Word :=
  ([p, symWord p].flatMap fun u =>
    (List.range u.length).map fun k => fromZero (u.map fun x => (x + k) % u.length)).eraseDups

def Row.members (r : Row) := dihedralMembers r.rep

def InRow (r : Row) (p : Word) : Prop := ∃ u ∈ r.members, CyclicEq u p

private def based (r : Row) : List Word :=
  r.members.flatMap fun u => (List.range (u.length + 1)).map fun k => rotPos k u

private theorem based_spec {r : Row} {p : Word} : p ∈ based r ↔ InRow r p := by
  simp only [based, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, k, _, h⟩
    exact ⟨u, hu, k, h⟩
  · rintro ⟨u, hu, hc⟩
    have h := (cyclicEqB_true_iff u p).mpr hc
    simp only [cyclicEqB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    exact ⟨u, hu, h.2⟩

private def inRowB (r : Row) (p : Word) := r.members.contains (fromZero p)

private theorem inRow_of_check {r : Row} {p : Word} (h : inRowB r p = true) : InRow r p :=
  ⟨fromZero p, List.contains_iff_mem.mp h, cyclicEq_symm ⟨_, rfl⟩⟩

def deleteAt (p : Word) : List Word := (applyWitness p.length p .tMinus).toList

theorem deleteAt_spec {p q : Word} : q ∈ deleteAt p ↔ TMinusAtHead p q := by
  rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [deleteAt, applyWitness, TMinusAtHead]
  · simp [deleteAt, applyWitness, TMinusAtHead]
  · simp only [deleteAt, applyWitness, Nat.lt_irrefl, ↓reduceIte, TMinusAtHead,
      List.cons.injEq, Bool.or_eq_true, beq_iff_eq]
    by_cases h : a + 1 = b ∨ b + 1 = a <;> simp [h] <;> grind

/-- An admissible exchange has an outer pair {m,w+1}, hence each parameter pair
    occurs among these candidates even when its endpoints occur in reverse order. -/
def exchangeAt (p : Word) : List Word :=
  (pairsAtZero p).filterMap fun uv =>
    applyWitness p.length p (.xMove (min uv.1 uv.2) (max uv.1 uv.2 - 1))

private theorem xWitness_spec (p q : Word) (m w : Nat) :
    applyWitness p.length p (.xMove m w) = some q ↔
      (p.length % 2 = 1 ∧ 5 ≤ p.length) ∧
      isValidXMW (pairsAtZero p) p.length m w = true ∧ p.map (swapMW m w) = q := by
  simp only [applyWitness, Nat.lt_irrefl, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  split <;> simp_all

theorem exchangeAt_spec {p q : Word} : q ∈ exchangeAt p ↔ XMoveAtZero p q := by
  simp only [exchangeAt, List.mem_filterMap, xWitness_spec]
  constructor
  · rintro ⟨uv, _, ⟨hodd, hlen⟩, hvalid, rfl⟩
    simp only [isValidXMW, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.all_eq_true] at hvalid
    obtain ⟨⟨⟨⟨hmw, hw⟩, ho⟩, hi⟩, hall⟩ := hvalid
    exact ⟨hodd, hlen, _, _, hmw, hw, ho, hi, hall, rfl⟩
  · rintro ⟨hodd, hlen, m, w, hmw, hw, ⟨⟨a,b⟩, hab, houter⟩, hi, hall, rfl⟩
    refine ⟨(a,b), hab, ⟨hodd, hlen⟩, ?_⟩
    have hp := houter
    simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    have hmin : min a b = m := by rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    have hmax : max a b - 1 = w := by rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    simp only [hmin, hmax, and_true]
    simp only [isValidXMW, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.all_eq_true]
    exact ⟨⟨⟨⟨hmw, hw⟩, ⟨(a,b), hab, houter⟩⟩, hi⟩, hall⟩

/-- Every output lands in a listed row, and every listed row has an actual witness. -/
def ExactSuccessors (r : Row) (move : Word → Word → Prop) (dest : List Row) : Prop :=
  (∀ p q, InRow r p → move p q → ∃ d ∈ dest, InRow d q) ∧
  (∀ d ∈ dest, ∃ p q, InRow r p ∧ move p q ∧ InRow d q)

private def checkSuccessors (r : Row) (moves : Word → List Word) (dest : List Row) : Bool :=
  let outputs := (based r).flatMap moves
  outputs.all (fun q => dest.any fun d => inRowB d q) &&
    dest.all (fun d => outputs.any fun q => inRowB d q)

private theorem exact_of_check {r : Row} {moves : Word → List Word}
    {move : Word → Word → Prop} {dest : List Row}
    (spec : ∀ {p q}, q ∈ moves p ↔ move p q)
    (h : checkSuccessors r moves dest = true) : ExactSuccessors r move dest := by
  simp only [checkSuccessors, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  constructor
  · intro p q hp hm
    obtain ⟨d, hd, hq⟩ := h.1 q (List.mem_flatMap.mpr ⟨p, based_spec.mpr hp, spec.mpr hm⟩)
    exact ⟨d, hd, inRow_of_check hq⟩
  · intro d hd
    obtain ⟨q, hout, hq⟩ := h.2 d hd
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hout
    exact ⟨p, q, based_spec.mp hp, spec.mp hm, inRow_of_check hq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem tableS1 (r : Row) :
    ExactSuccessors r XMoveAtZero r.exchanges ∧ ExactSuccessors r TMinusAtHead r.deletions := by
  constructor
  · apply exact_of_check exchangeAt_spec
    cases r <;> decide +kernel
  · apply exact_of_check deleteAt_spec
    cases r <;> decide +kernel

def Row.size : Row → Nat
  | .A | .C | .D => 26
  | .B | .F | .G => 22
  | .E => 9

theorem tableS1_sizes (r : Row) : r.members.length = r.size := by cases r <;> decide

set_option maxHeartbeats 2000000 in
private theorem normalized_mem {r : Row} {p : Word} (hp : InRow r p) : fromZero p ∈ r.members := by
  have h : (based r).all (inRowB r) = true := by cases r <;> decide +kernel
  exact List.contains_iff_mem.mp ((List.all_eq_true.mp h) p (based_spec.mpr hp))

/-- Even with arbitrary basepoints, a word belongs to at most one row. -/
theorem row_unique {r s : Row} {p : Word} (hr : InRow r p) (hs : InRow s p) : r = s := by
  let label (u : Word) := [Row.A, .C, .D, .B, .F, .G, .E].find? (fun d => d.members.contains u)
  have correct (d : Row) : d.members.all (fun u => label u == some d) = true := by
    cases d <;> decide +kernel
  have lookup (d : Row) (h : InRow d p) : label (fromZero p) = some d :=
    beq_iff_eq.mp ((List.all_eq_true.mp (correct d)) _ (normalized_mem h))
  exact Option.some.inj ((lookup r hr).symm.trans (lookup s hs))

private theorem row_cyclic {r : Row} {p q : Word} (hp : InRow r p) (hc : CyclicEq p q) :
    InRow r q := by
  obtain ⟨u, hu, hup⟩ := hp
  exact ⟨u, hu, cyclicEq_trans hup hc⟩

private theorem row_symmetries {r : Row} {u : Word} (hu : u ∈ r.members) :
    InRow r (rotHeight u) ∧ InRow r (symWord u) := by
  have h : r.members.all (fun v => inRowB r (rotHeight v) && inRowB r (symWord v)) = true := by
    cases r <;> decide +kernel
  have hs := (List.all_eq_true.mp h) u hu
  simp only [Bool.and_eq_true] at hs
  exact ⟨inRow_of_check hs.1, inRow_of_check hs.2⟩

private theorem nonincreasing_step {p q : Word} (r : Row) (hp : InRow r p)
    (hm : StepM p q) (hle : q.length ≤ p.length) : ∃ d, InRow d q := by
  cases hm with
  | cyclic hc => exact ⟨r, row_cyclic hp hc⟩
  | rot =>
    obtain ⟨u, hu, k, rfl⟩ := hp
    rw [rotHeight_rotPos]
    exact ⟨r, row_cyclic (row_symmetries hu).1 ⟨k, rfl⟩⟩
  | sym =>
    obtain ⟨u, hu, k, rfl⟩ := hp
    exact ⟨r, row_cyclic (row_symmetries hu).2 (cyclicEq_symm (symWord_rotPos k u))⟩
  | tPlus ht =>
    obtain ⟨j,m,rev,hj,_,rfl⟩ := ht
    rw [tPlusAt_length _ _ _ _ hj] at hle
    omega
  | tMinus hd =>
    obtain ⟨d, _, hq⟩ := (tableS1 r).2.1 _ _ hp hd
    exact ⟨d, hq⟩
  | xMove hx =>
    obtain ⟨d, _, hq⟩ := (tableS1 r).1.1 _ _ hp hx
    exact ⟨d, hq⟩

private theorem stays_in_table {p q : Word} (h : ReachableNonincreasing p q) :
    (∃ r, InRow r p) → ∃ r, InRow r q := by
  induction h with
  | refl => exact id
  | step hm hle _ ih =>
    rintro ⟨r, hp⟩
    exact ih (nonincreasing_step r hp hm hle)

theorem nonincreasing_length {q : Word} (h : ReachableNonincreasing start q) : 9 ≤ q.length := by
  have hstart : inRowB .A start = true := by decide
  obtain ⟨r, u, hu, hc⟩ := stays_in_table h ⟨.A, inRow_of_check hstart⟩
  have hmin : r.members.all (fun p => decide (9 ≤ p.length)) = true := by cases r <;> decide
  rw [← cyclicEq_length hc]
  exact of_decide_eq_true ((List.all_eq_true.mp hmin) u hu)

theorem no_seven {q : Word} (hq : q.length = 7) : ¬ ReachableNonincreasing start q := by
  intro h
  have := nonincreasing_length h
  omega

/-- The lower bound applies at every cap and to every seven-petal endpoint. -/
theorem seven_requires_insertion {B k : Nat} {q : Word} (hq : q.length = 7)
    (path : ReachableWithInsertions B k start q) : 1 ≤ k := by
  cases k with
  | zero => cases path with | finish _ seg => exact (no_seven hq seg).elim
  | succ => omega

set_option maxHeartbeats 8000000 in
/-- Table S1's row E is also the nine-petal orbit used in the one-insertion obstruction.
    Test both insertion orders and all eleven basepoints before applying the obstruction. -/
private theorem no_exchange_after_insertion :
    ∀ u ∈ Row.E.members, ∀ j < 9, ∀ m ≤ 9, ∀ rev : Bool, ∀ s < 11,
      hasXMoveAtZeroB (rotPos s (tPlusAt u j m rev)) = false := by
  have cert : (List.range 9).all (fun i => (List.range 9).all (fun j =>
      (List.range 10).all fun m => [false, true].all fun rev =>
        let v := tPlusAt (Row.E.members[i]!) j m rev
        (List.range 11).all fun s => !hasXMoveAtZeroB (rotPos s v))) = true := by
    simp only [show List.range 9 = [0,1,2,3,4,5,6,7,8] from rfl, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at cert
  intro u hu j hj m hm rev s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hi9 : i < 9 := by simpa only [tableS1_sizes, Row.size] using hi
  simpa only [getElem!_pos Row.E.members i hi] using
    cert i hi9 j hj m (by omega) rev (by cases rev <;> simp) s hs

theorem f_locks {q : Word} (hq : q.length < 9) : ¬ ReachableBounded 11 f q := by
  apply super_rigid_locks_auto 9 (by decide) (by decide) Row.E.members
  · have hw : ∀ u ∈ Row.E.members, isPetalWordB u = true ∧ u.length = 9 := by decide
    intro u hu
    exact ⟨(isPetalWordB_true_iff u).mp (hw u hu).1, (hw u hu).2⟩
  · intro u hu
    exact ⟨u, hu, cyclicEq_symm ⟨1, rfl⟩⟩
  · intro u hu
    obtain ⟨v, hv, hc⟩ := (row_symmetries hu).1
    exact ⟨v, hv, cyclicEq_symm hc⟩
  · intro u hu
    obtain ⟨v, hv, hc⟩ := (row_symmetries hu).2
    exact ⟨v, hv, cyclicEq_symm hc⟩
  · decide
  · decide
  · exact no_exchange_after_insertion
  · decide
  · exact hq

/-- The least cap for reaching any seven-petal word from f is 13, four above its length. -/
theorem f_excess_four (B : Nat) :
    (∃ q : Word, q.length = 7 ∧ ReachableBounded B f q) ↔ 13 ≤ B := by
  exact HasLeastPeak.of_odd_cap (B := 11) (by decide) ((isPetalWordB_true_iff f).mp (by decide))
    (show target.length = 7 from rfl) f_reduces (fun _ hq => f_locks (by omega)) B

theorem insertion_excess_chain : HasExcess 7 f 4 ∧ HasExcess 7 f₁ 2 ∧ HasExcess 7 start 0 := by
  have hf : HasExcess 7 f 4 := f_excess_four
  have h₁ : HasExcess 7 f₁ 2 := (Insertions.refl.snoc first_step).excess hf
  have next : Insertions f₁ 1 start := Insertions.refl.snoc second_insertion
  exact ⟨hf, h₁, next.excess h₁⟩

/-- The second nine-petal figure-eight word `v`, reducing to `target` within 9 petals (excess 0). -/
def v : Word := [0, 7, 3, 5, 1, 6, 8, 2, 4]

theorem v_reduces : ReachableBounded 9 v target :=
  (ReachableNonincreasing.of_transcript [.cyc 6, .xMove 0 6, .cyc 8, .tMinus, .cyc 6]
    (by decide)).bounded (by decide)

theorem v_excess_zero : HasExcess 7 v 0 := by
  intro B
  exact ⟨fun ⟨_, _, path⟩ => path.head_le, fun hB => ⟨target, rfl, v_reduces.mono hB⟩⟩

/-- Deleting a mixed inserted/old pair across the cyclic position cut on `L_5`. -/
theorem L5_cyclic_cut_deletion :
    let L5 : Word := [0, 2, 4, 1, 3]
    let ins := tPlusAt L5 0 0 false
    let shifted := rotPos 2 (ins.map fun x => (x + 6) % 7)
    ins = [0, 1, 2, 4, 6, 3, 5] ∧
    shifted = [1, 3, 5, 2, 4, 6, 0] ∧
    TMinusAtHead (rotPos 6 shifted) (rotPos 3 L5) :=
  ⟨rfl, rfl, ⟨0, 1, [3, 5, 2, 4, 6], rfl, Or.inl rfl, rfl⟩⟩

private def rotHStep : Nat → Word → Word
  | 0, p => p
  | k + 1, p => rotHeight (rotHStep k p)

private theorem rotHStep_noninc (k : Nat) (p : Word) :
    ReachableNonincreasing p (rotHStep k p) := by
  induction k with
  | zero => exact .refl p
  | succ k ih =>
    exact ih.trans (.step .rot (by simp) (.refl _))

private theorem rotHStep_map {p : Word} (hlt : ∀ x ∈ p, x < p.length) (k : Nat) :
    rotHStep k p = p.map (fun x => (x + k) % p.length) := by
  induction k with
  | zero =>
    simp only [rotHStep, Nat.add_zero]
    calc
      p = p.map id := (List.map_id p).symm
      _ = p.map (fun x => x % p.length) :=
        List.map_congr_left fun x hx => (Nat.mod_eq_of_lt (hlt x hx)).symm
  | succ k ih =>
    rw [rotHStep, ih]
    unfold rotHeight
    rw [List.length_map, List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp [Function.comp]
    rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem row_rep_lt (r : Row) : ∀ x ∈ r.rep, x < r.rep.length := by
  have h : r.rep.all (fun x => decide (x < r.rep.length)) = true := by cases r <;> decide
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem symWord_involutive {u : Word} (hlt : ∀ x ∈ u, x < u.length) :
    symWord (symWord u) = u := by
  unfold symWord
  rw [List.length_map, List.length_reverse, ← List.map_reverse, List.reverse_reverse, List.map_map]
  calc
    u.map ((fun x => u.length - 1 - x) ∘ fun x => u.length - 1 - x) = u.map id :=
      List.map_congr_left fun x hx => by
        have := hlt x hx; dsimp [Function.comp]; omega
    _ = u := List.map_id u

private theorem symWord_lt {u : Word} (hlt : ∀ x ∈ u, x < u.length) :
    ∀ x ∈ symWord u, x < (symWord u).length := by
  intro x hx
  unfold symWord at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hylt := hlt y (List.mem_reverse.mp hy)
  simp only [symWord_length]
  omega

private theorem cyclic_noninc {p q : Word} (hc : CyclicEq p q) : ReachableNonincreasing p q :=
  .step (.cyclic hc) (Nat.le_of_eq (cyclicEq_length hc).symm) (.refl q)

private theorem inRow_equiv_rep {r : Row} {p : Word} (hp : InRow r p) :
    ReachableNonincreasing r.rep p ∧ ReachableNonincreasing p r.rep := by
  obtain ⟨u, hu, hup⟩ := hp
  have hcert : r.members.all (fun w =>
      [r.rep, symWord r.rep].any fun base =>
        (List.range base.length).any fun k =>
          w == fromZero (base.map fun x => (x + k) % base.length)) = true := by
    cases r <;> decide
  have hmem := (List.all_eq_true.mp hcert) u hu
  simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_range, beq_iff_eq] at hmem
  rcases hmem with ⟨base, hbase, k, hk, rfl⟩
  have hrep_lt := row_rep_lt r
  have hbase_lt : ∀ x ∈ base, x < base.length := by
    rcases hbase with rfl | rfl
    · exact hrep_lt
    · exact symWord_lt hrep_lt
  have hto_base : ReachableNonincreasing r.rep base := by
    rcases hbase with rfl | rfl
    · exact .refl _
    · exact .step .sym (by simp) (.refl _)
  have hfrom_base : ReachableNonincreasing base r.rep := by
    rcases hbase with rfl | rfl
    · exact .refl _
    · exact .step .sym (by simp) (by rw [symWord_involutive hrep_lt]; exact .refl _)
  let shifted := base.map (fun x => (x + k) % base.length)
  have hshift_eq : shifted = rotHStep k base := (rotHStep_map hbase_lt k).symm
  have hshift_lt : ∀ x ∈ shifted, x < shifted.length := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩
    simpa [shifted] using Nat.mod_lt (y + k) (by omega : 0 < base.length)
  have hback_eq : rotHStep (base.length - k) shifted = base := by
    rw [rotHStep_map hshift_lt]
    simp only [shifted, List.length_map, List.map_map]
    calc
      base.map ((fun x => (x + (base.length - k)) % base.length) ∘
          fun x => (x + k) % base.length) = base.map id := by
        apply List.map_congr_left
        intro x hx
        have hxlt := hbase_lt x hx
        dsimp [Function.comp]
        rw [Nat.mod_add_mod, show x + k + (base.length - k) = x + base.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
      _ = base := List.map_id base
  constructor
  · exact hto_base.trans ((hshift_eq ▸ rotHStep_noninc k base).trans
      ((cyclic_noninc ⟨_, rfl⟩).trans (cyclic_noninc hup)))
  · exact (cyclic_noninc (cyclicEq_symm hup)).trans
      ((cyclic_noninc (cyclicEq_symm ⟨_, rfl⟩)).trans
        ((hback_eq ▸ rotHStep_noninc (base.length - k) shifted).trans hfrom_base))

private theorem row_step_x {r d : Row} (hd : d ∈ r.exchanges) :
    ReachableNonincreasing r.rep d.rep := by
  obtain ⟨p, q, hp, hx, hq⟩ := (tableS1 r).1.2 d hd
  exact (inRow_equiv_rep hp).1.trans
    ((ReachableNonincreasing.step (.xMove hx) (Nat.le_of_eq (xMoveAtZero_length hx)) (.refl q)).trans
      (inRow_equiv_rep hq).2)

private theorem row_step_d {r d : Row} (hd : d ∈ r.deletions) :
    ReachableNonincreasing r.rep d.rep := by
  obtain ⟨p, q, hp, hdel, hq⟩ := (tableS1 r).2.2 d hd
  have hlen := tMinusAtHead_length hdel
  exact (inRow_equiv_rep hp).1.trans
    ((ReachableNonincreasing.step (.tMinus hdel) (by omega) (.refl q)).trans
      (inRow_equiv_rep hq).2)

/-- Exact characterization of Table S1: a word is reachable from `w` (`start`) by nonincreasing
    moves if and only if it belongs to one of the seven orbits in Table S1. -/
theorem tableS1_exact_reachable {q : Word} :
    ReachableNonincreasing start q ↔ ∃ r : Row, InRow r q := by
  have hstartA : InRow .A start := inRow_of_check (by decide)
  constructor
  · intro h
    exact stays_in_table h ⟨.A, hstartA⟩
  · rintro ⟨r, hr⟩
    have hA_to_r : ReachableNonincreasing Row.A.rep r.rep := by
      cases r with
      | A => exact .refl _
      | C => exact row_step_x (by decide)
      | D => exact row_step_x (by decide)
      | B => exact row_step_d (by decide)
      | F => exact (row_step_x (r := .A) (d := .C) (by decide)).trans (row_step_d (by decide))
      | G => exact (row_step_x (r := .A) (d := .D) (by decide)).trans (row_step_d (by decide))
      | E => exact (row_step_d (r := .A) (d := .B) (by decide)).trans (row_step_d (by decide))
    exact (inRow_equiv_rep hstartA).2.trans (hA_to_r.trans (inRow_equiv_rep hr).1)

/-- Lexicographic order on petal words. -/
def wordLe : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then wordLe as bs else decide (a < b)

/-- Every Table S1 row representative is lexicographically least among the zero-initial words
    in its dihedral orbit. -/
theorem tableS1_reps_lex_min (r : Row) :
    ∀ u ∈ r.members, wordLe r.rep u = true := by
  have h : r.members.all (fun u => wordLe r.rep u) = true := by cases r <;> decide
  exact List.all_eq_true.mp h

end FigureEight
end HardPetal
