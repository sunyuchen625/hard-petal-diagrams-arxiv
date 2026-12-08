import HardPetal.Basic

namespace HardPetal

def gShift (m x : Nat) : Nat :=
  if x < m then x else x + 2

def tPlusAt (p : Word) (j m : Nat) (rev : Bool) : Word :=
  let gp := p.map (gShift m)
  let pair := if rev then [m + 1, m] else [m, m + 1]
  gp.take j ++ pair ++ gp.drop j

def TPlusStep (p q : Word) : Prop :=
  ∃ j m rev, j ≤ p.length ∧ m ≤ p.length ∧ q = tPlusAt p j m rev

def TMinusAtHead (p q : Word) : Prop :=
  ∃ a b rest, p = a :: b :: rest ∧ (a + 1 = b ∨ b + 1 = a) ∧
    q = rest.map (fun x => if x < min a b then x else x - 2)

def hasTMinusHeadB : Word → Bool
  | a :: b :: _ => (a + 1 == b) || (b + 1 == a)
  | _ => false

theorem not_TMinusAtHead_of_false {p : Word} (h : hasTMinusHeadB p = false) :
    ¬ ∃ q, TMinusAtHead p q := by
  rintro ⟨q, a, b, rest, rfl, hab, _⟩
  simp only [hasTMinusHeadB, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  rcases hab with h1 | h1
  · exact h.1 h1
  · exact h.2 h1

def pairsAdj : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: pairsAdj rest
  | _ => []

def pairsAtZero (p : Word) : List (Nat × Nat) :=
  match p with
  | [] => []
  | _ :: rest => pairsAdj rest

def swapMW (m w x : Nat) : Nat :=
  if x = m then m + 1
  else if x = m + 1 then m
  else if x = w then w + 1
  else if x = w + 1 then w
  else x

def samePair (u v a b : Nat) : Bool :=
  (u == a && v == b) || (u == b && v == a)

def validOtherPair (m w u v : Nat) : Bool :=
  samePair u v m (w + 1) || samePair u v (m + 1) w ||
  ((decide (m + 2 ≤ u && u ≤ w - 1)) == (decide (m + 2 ≤ v && v ≤ w - 1)))

def isValidXMW (ps : List (Nat × Nat)) (N m w : Nat) : Bool :=
  decide (m + 2 ≤ w) && decide (w + 1 < N) &&
  ps.any (fun uv => samePair uv.1 uv.2 m (w + 1)) &&
  ps.any (fun uv => samePair uv.1 uv.2 (m + 1) w) &&
  ps.all (fun uv => validOtherPair m w uv.1 uv.2)

def hasXMoveAtZeroB (p : Word) : Bool :=
  if p.length % 2 != 1 || p.length < 5 then false
  else
    let ps := pairsAtZero p
    ps.any (fun uv =>
      let m := min uv.1 uv.2
      let hi := max uv.1 uv.2
      if hi == 0 then false else isValidXMW ps p.length m (hi - 1))

def XMoveAtZero (p q : Word) : Prop :=
  p.length % 2 = 1 ∧ p.length ≥ 5 ∧
  ∃ m w, m + 2 ≤ w ∧ w + 1 < p.length ∧
    (∃ uv ∈ pairsAtZero p, samePair uv.1 uv.2 m (w + 1) = true) ∧
    (∃ uv ∈ pairsAtZero p, samePair uv.1 uv.2 (m + 1) w = true) ∧
    (∀ uv ∈ pairsAtZero p, validOtherPair m w uv.1 uv.2 = true) ∧
    q = p.map (swapMW m w)

theorem not_XMoveAtZero_of_false {p : Word} (h : hasXMoveAtZeroB p = false) :
    ¬ ∃ q, XMoveAtZero p q := by
  rintro ⟨q, hodd, hge, m, w, hmw, hwN, ⟨⟨u1, v1⟩, hmem1, hsp1⟩, h2, hall, _⟩
  unfold hasXMoveAtZeroB at h
  have hcond : (p.length % 2 != 1 || decide (p.length < 5)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
    refine ⟨?_, hge⟩
    simp [hodd]
  rw [hcond] at h
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_false] at h
  have huv := h (u1, v1) hmem1
  have hsp1_raw : samePair u1 v1 m (w + 1) = true := hsp1
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp1
  have hmin : min u1 v1 = m := by
    rcases hsp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hmax : max u1 v1 = w + 1 := by
    rcases hsp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [hmin, hmax] at huv
  have hne0 : (w + 1 == 0) = false := by simp
  rw [hne0] at huv
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at huv
  have hvalid : isValidXMW (pairsAtZero p) p.length m w = true := by
    unfold isValidXMW
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨hmw, hwN⟩, ⟨(u1, v1), hmem1, hsp1_raw⟩⟩, ?_⟩, hall⟩
    rcases h2 with ⟨uv2, hmem2, hsp2⟩
    exact ⟨uv2, hmem2, hsp2⟩
  rw [hvalid] at huv
  exact huv rfl

inductive StepM : Word → Word → Prop
  | cyclic {p q} : CyclicEq p q → StepM p q
  | rot {p} : StepM p (rotHeight p)
  | sym {p} : StepM p (symWord p)
  | tPlus {p q} : TPlusStep p q → StepM p q
  | tMinus {p q} : TMinusAtHead p q → StepM p q
  | xMove {p q} : XMoveAtZero p q → StepM p q

inductive ReachableBounded (B : Nat) : Word → Word → Prop
  | refl (p : Word) : p.length ≤ B → ReachableBounded B p p
  | step (p r q : Word) : p.length ≤ B → StepM p r → ReachableBounded B r q → ReachableBounded B p q

theorem ReachableBounded.head_le {B : Nat} {p q : Word} (h : ReachableBounded B p q) :
    p.length ≤ B := by
  cases h with
  | refl _ hle => exact hle
  | step _ _ _ hle _ _ => exact hle

theorem ReachableBounded.trans {B : Nat} {p r q : Word}
    (h1 : ReachableBounded B p r) (h2 : ReachableBounded B r q) : ReachableBounded B p q := by
  induction h1 with
  | refl _ _ => exact h2
  | step p r' _ hle hstep _ ih => exact ReachableBounded.step p r' q hle hstep (ih h2)

theorem tPlusAt_length (p : Word) (j m : Nat) (rev : Bool) (hj : j ≤ p.length) :
    (tPlusAt p j m rev).length = p.length + 2 := by
  unfold tPlusAt
  simp only [List.length_append, List.length_take, List.length_drop, List.length_map]
  cases rev <;> simp <;> omega

theorem tMinusAtHead_length {p q : Word} (h : TMinusAtHead p q) :
    q.length + 2 = p.length := by
  rcases h with ⟨a, b, rest, rfl, _, rfl⟩
  simp

theorem xMoveAtZero_length {p q : Word} (h : XMoveAtZero p q) :
    q.length = p.length := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  simp

inductive StepWitness
  | cyc (k : Nat)
  | rot
  | sym
  | tPlus (j m : Nat) (rev : Bool)
  | tMinus
  | xMove (m w : Nat)
  deriving Repr, DecidableEq

def applyWitness (B : Nat) (p : Word) (s : StepWitness) : Option Word :=
  if p.length > B then none
  else match s with
  | .cyc k => some (rotPos k p)
  | .rot => some (rotHeight p)
  | .sym => some (symWord p)
  | .tPlus j m rev =>
    if j ≤ p.length && m ≤ p.length && p.length + 2 ≤ B then
      some (tPlusAt p j m rev)
    else none
  | .tMinus =>
    match p with
    | a :: b :: rest =>
      if a + 1 == b || b + 1 == a then
        some (rest.map (fun x => if x < min a b then x else x - 2))
      else none
    | _ => none
  | .xMove m w =>
    let ps := pairsAtZero p
    if p.length % 2 == 1 && p.length ≥ 5 && isValidXMW ps p.length m w then
      some (p.map (swapMW m w))
    else none

theorem applyWitness_sound {B : Nat} {p q : Word} {s : StepWitness}
    (h : applyWitness B p s = some q) : p.length ≤ B ∧ q.length ≤ B ∧ StepM p q := by
  unfold applyWitness at h
  split at h
  · cases h
  · next hle =>
    have hp : p.length ≤ B := Nat.le_of_not_lt hle
    cases s with
    | cyc k =>
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨hp, ?_, StepM.cyclic ⟨k, rfl⟩⟩
      simpa [rotPos_length] using hp
    | rot =>
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨hp, ?_, StepM.rot⟩
      simpa [rotHeight_length] using hp
    | sym =>
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨hp, ?_, StepM.sym⟩
      simpa [symWord_length] using hp
    | tPlus j m rev =>
      simp only at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨hp, ?_, StepM.tPlus ⟨j, m, rev, hcond.1.1, hcond.1.2, rfl⟩⟩
        rw [tPlusAt_length p j m rev hcond.1.1]
        exact hcond.2
      · cases h
    | tMinus =>
      cases p with
      | nil => cases h
      | cons a rest0 =>
        cases rest0 with
        | nil => cases h
        | cons b rest =>
          simp only at h
          split at h
          · next hcond =>
            simp only [Bool.or_eq_true, beq_iff_eq] at hcond
            simp only [Option.some.injEq] at h
            subst h
            have htm : TMinusAtHead (a :: b :: rest)
                (rest.map (fun x => if x < min a b then x else x - 2)) :=
              ⟨a, b, rest, rfl, hcond, rfl⟩
            refine ⟨hp, ?_, StepM.tMinus htm⟩
            simp only [List.length_map]
            simp only [List.length_cons] at hp
            omega
          · cases h
    | xMove m w =>
      simp only at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        simp only [Option.some.injEq] at h
        subst h
        have hxm : isValidXMW (pairsAtZero p) p.length m w = true := hcond.2
        unfold isValidXMW at hxm
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at hxm
        rcases hxm with ⟨⟨⟨⟨hmw, hwN⟩, h1⟩, h2⟩, hall⟩
        have hx : XMoveAtZero p (p.map (swapMW m w)) :=
          ⟨hcond.1.1, hcond.1.2, m, w, hmw, hwN, h1, h2, hall, rfl⟩
        refine ⟨hp, ?_, StepM.xMove hx⟩
        simpa [List.length_map] using hp
      · cases h

def verifyTranscriptB (B : Nat) (p q : Word) : List StepWitness → Bool
  | [] => p.length ≤ B && p == q
  | s :: rest =>
    match applyWitness B p s with
    | none => false
    | some r => verifyTranscriptB B r q rest

theorem reachable_of_verifyTranscriptB (B : Nat) (p q : Word) (steps : List StepWitness)
    (h : verifyTranscriptB B p q steps = true) : ReachableBounded B p q := by
  induction steps generalizing p with
  | nil =>
    simp only [verifyTranscriptB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hle, heq⟩
    subst heq
    exact ReachableBounded.refl p hle
  | cons s rest ih =>
    simp only [verifyTranscriptB] at h
    cases happ : applyWitness B p s with
    | none => rw [happ] at h; cases h
    | some r =>
      rw [happ] at h
      obtain ⟨hp, _, hstep⟩ := applyWitness_sound happ
      exact ReachableBounded.step p r q hp hstep (ih r h)

-- ---------- IsPetalWord preservation under T+, T-, X, StepM ----------

theorem IsPetalWord.tPlusAt {p : Word} (hp : IsPetalWord p) (j m : Nat) (hj : j ≤ p.length)
    (hm : m ≤ p.length) (rev : Bool) : IsPetalWord (HardPetal.tPlusAt p j m rev) := by
  have hlen : (HardPetal.tPlusAt p j m rev).length = p.length + 2 := tPlusAt_length p j m rev hj
  apply IsPetalWord.of_nodup_lt (by have := hp.1; rw [hlen]; omega) (by have := hp.2.1; rw [hlen]; omega)
  · unfold HardPetal.tPlusAt
    let gp := p.map (gShift m)
    let pair := if rev then [m + 1, m] else [m, m + 1]
    have hgp_nd : gp.Nodup := by
      apply nodup_map_lt_gen p.length p hp.nodup (fun x hx => hp.mem_lt hx)
      intro x y hx hy hxy
      unfold gShift at hxy
      split at hxy <;> split at hxy <;> omega
    have htd : (gp.take j ++ gp.drop j).Nodup := by
      rwa [List.take_append_drop]
    have hsplit := List.nodup_append.mp htd
    have hp_nd : pair.Nodup := by cases rev <;> simp [pair]
    have hdisj1 : ∀ a ∈ gp.take j, ∀ b ∈ pair, a ≠ b := by
      intro a ha b hb
      have ha' := List.mem_of_mem_take ha
      rw [List.mem_map] at ha'
      rcases ha' with ⟨x, _, rfl⟩
      unfold gShift; cases rev <;> simp [pair] at hb <;> split <;> omega
    have hdisj2 : ∀ a ∈ gp.drop j, ∀ b ∈ pair, a ≠ b := by
      intro a ha b hb
      have ha' := List.mem_of_mem_drop ha
      rw [List.mem_map] at ha'
      rcases ha' with ⟨x, _, rfl⟩
      unfold gShift; cases rev <;> simp [pair] at hb <;> split <;> omega
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hsplit.1, hp_nd, hdisj1⟩, hsplit.2.1, ?_⟩
    intro a ha b hb
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hsplit.2.2 a ha b hb
    · exact fun heq => hdisj2 b hb a ha heq.symm
  · intro z hz
    rw [hlen]
    unfold HardPetal.tPlusAt at hz
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hz)
      have := hp.mem_lt hx
      unfold gShift; split <;> omega
    · cases rev <;> simp at hz <;> omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hz)
      have := hp.mem_lt hx
      unfold gShift; split <;> omega

theorem IsPetalWord.tMinusAtHead {p q : Word} (hp : IsPetalWord p) (htm : TMinusAtHead p q) :
    IsPetalWord q := by
  rcases htm with ⟨a, b, rest, rfl, hab, rfl⟩
  have hp_len : (a :: b :: rest).length ≥ 3 := by
    have := hp.1
    simp only [List.length_cons] at this ⊢
    omega
  have hnd := hp.nodup
  have ha_lt : a < (a :: b :: rest).length := hp.mem_lt (by simp)
  have hb_lt : b < (a :: b :: rest).length := hp.mem_lt (by simp)
  have hnd_a : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
  have hnd_b : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have hqlen : (rest.map (fun x => if x < min a b then x else x - 2)).length = rest.length := by simp
  have hlen_rel : rest.length + 2 = (a :: b :: rest).length := by simp
  apply IsPetalWord.of_nodup_lt
  · rw [hqlen]; have := hp.1; simp only [List.length_cons] at this; omega
  · rw [hqlen]; simp only [List.length_cons] at hp_len; omega
  · apply nodup_map_mem rest hnd_rest
    intro x y hx hy hxy
    have hxa : x ≠ a := fun h => hnd_a (List.mem_cons_of_mem b (h ▸ hx))
    have hxb : x ≠ b := fun h => hnd_b (h ▸ hx)
    have hya : y ≠ a := fun h => hnd_a (List.mem_cons_of_mem b (h ▸ hy))
    have hyb : y ≠ b := fun h => hnd_b (h ▸ hy)
    by_cases hxmin : x < min a b <;> by_cases hymin : y < min a b <;>
      simp [hxmin, hymin] at hxy <;> omega
  · intro z hz
    rw [hqlen]
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hx_lt : x < (a :: b :: rest).length := hp.mem_lt (by simp [hx])
    have hxa : x ≠ a := fun h => hnd_a (List.mem_cons_of_mem b (h ▸ hx))
    have hxb : x ≠ b := fun h => hnd_b (h ▸ hx)
    by_cases hxmin : x < min a b
    · simp [hxmin]; omega
    · simp [hxmin]; omega

theorem swapMW_eval_lt (m w z : Nat) (hmw : m + 2 ≤ w) :
    (z = m → swapMW m w z = m + 1) ∧
    (z = m + 1 → swapMW m w z = m) ∧
    (z = w → swapMW m w z = w + 1) ∧
    (z = w + 1 → swapMW m w z = w) ∧
    (z ≠ m → z ≠ m + 1 → z ≠ w → z ≠ w + 1 → swapMW m w z = z) := by
  refine ⟨fun h => by unfold swapMW; split <;> omega,
    fun h => by unfold swapMW; repeat (split <;> try omega),
    fun h => by unfold swapMW; repeat (split <;> try omega),
    fun h => by unfold swapMW; repeat (split <;> try omega),
    fun h1 h2 h3 h4 => by unfold swapMW; repeat (split <;> try omega)⟩

theorem swapMW_invol (m w : Nat) (hmw : m + 2 ≤ w) (z : Nat) : swapMW m w (swapMW m w z) = z := by
  have E := swapMW_eval_lt m w
  by_cases h1 : z = m
  · rw [(E z hmw).1 h1, (E (m + 1) hmw).2.1 rfl, h1]
  · by_cases h2 : z = m + 1
    · rw [(E z hmw).2.1 h2, (E m hmw).1 rfl, h2]
    · by_cases h3 : z = w
      · rw [(E z hmw).2.2.1 h3, (E (w + 1) hmw).2.2.2.1 rfl, h3]
      · by_cases h4 : z = w + 1
        · rw [(E z hmw).2.2.2.1 h4, (E w hmw).2.2.1 rfl, h4]
        · rw [(E z hmw).2.2.2.2 h1 h2 h3 h4, (E z hmw).2.2.2.2 h1 h2 h3 h4]

theorem IsPetalWord.xMoveAtZero {p q : Word} (hp : IsPetalWord p) (hx : XMoveAtZero p q) :
    IsPetalWord q := by
  rcases hx with ⟨hodd, hge, m, w, hmw, hwN, _, _, _, rfl⟩
  have hlen : (p.map (swapMW m w)).length = p.length := by simp
  apply IsPetalWord.of_nodup_lt (by rw [hlen]; exact hodd) (by rw [hlen]; omega)
  · apply nodup_map_lt_gen p.length p hp.nodup (fun x h => hp.mem_lt h)
    intro x y _ _ hxy
    have hinv := congrArg (swapMW m w) hxy
    rwa [swapMW_invol m w hmw, swapMW_invol m w hmw] at hinv
  · intro z hz
    rw [hlen]
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx', rfl⟩
    have hxlt := hp.mem_lt hx'
    have E := swapMW_eval_lt m w x hmw
    by_cases h1 : x = m
    · rw [E.1 h1]; omega
    · by_cases h2 : x = m + 1
      · rw [E.2.1 h2]; omega
      · by_cases h3 : x = w
        · rw [E.2.2.1 h3]; omega
        · by_cases h4 : x = w + 1
          · rw [E.2.2.2.1 h4]; omega
          · rw [E.2.2.2.2 h1 h2 h3 h4]; exact hxlt

theorem StepM.preserves_isPetalWord {p q : Word} (hp : IsPetalWord p) (h : StepM p q) :
    IsPetalWord q := by
  cases h with
  | cyclic hc => exact hc.isPetalWord hp
  | rot => exact hp.rotHeight
  | sym => exact hp.symWord
  | tPlus ht =>
    rcases ht with ⟨j, m, rev, hj, hm, rfl⟩
    exact hp.tPlusAt j m hj hm rev
  | tMinus htm => exact hp.tMinusAtHead htm
  | xMove hx => exact hp.xMoveAtZero hx

theorem ReachableBounded.preserves_isPetalWord {B : Nat} {p q : Word}
    (hp : IsPetalWord p) (h : ReachableBounded B p q) : IsPetalWord q := by
  induction h with
  | refl _ _ => exact hp
  | step _ _ _ _ hstep _ ih => exact ih (hstep.preserves_isPetalWord hp)

theorem ReachableBounded.mono {B₁ B₂ : Nat} {p q : Word}
    (hB : B₁ ≤ B₂) (h : ReachableBounded B₁ p q) : ReachableBounded B₂ p q := by
  induction h with
  | refl p hle => exact ReachableBounded.refl p (Nat.le_trans hle hB)
  | step p r q hle hstep _ ih =>
    exact ReachableBounded.step p r q (Nat.le_trans hle hB) hstep ih

theorem pairsAdj_map (L : List Nat) (f : Nat → Nat) :
    pairsAdj (L.map f) = (pairsAdj L).map (fun uv => (f uv.1, f uv.2)) := by
  match L with
  | [] => simp [pairsAdj]
  | [_] => simp [pairsAdj]
  | a :: b :: rest =>
    simp only [List.map_cons, pairsAdj]
    rw [pairsAdj_map rest f]

theorem pairsAtZero_map (p : Word) (f : Nat → Nat) :
    pairsAtZero (p.map f) = (pairsAtZero p).map (fun uv => (f uv.1, f uv.2)) := by
  cases p with
  | nil => simp [pairsAtZero]
  | cons a rest => simp [pairsAtZero, pairsAdj_map]

theorem mem_pairsAdj_mem' (L : List Nat) (u v : Nat) (h : (u, v) ∈ pairsAdj L) :
    u ∈ L ∧ v ∈ L := by
  match L with
  | [] => simp [pairsAdj] at h
  | [_] => simp [pairsAdj] at h
  | x :: y :: rest =>
    simp only [pairsAdj, List.mem_cons] at h
    rcases h with h0 | hrest
    · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩; exact ⟨by simp, by simp⟩
    · obtain ⟨hx, hy⟩ := mem_pairsAdj_mem' rest u v hrest
      exact ⟨by simp [hx], by simp [hy]⟩

theorem mem_pairsAtZero_mem {p : Word} {u v : Nat} (h : (u, v) ∈ pairsAtZero p) :
    u ∈ p ∧ v ∈ p := by
  cases p with
  | nil => simp [pairsAtZero] at h
  | cons a rest =>
    simp only [pairsAtZero] at h
    obtain ⟨hu, hv⟩ := mem_pairsAdj_mem' rest u v h
    exact ⟨by simp [hu], by simp [hv]⟩

theorem xMoveAtZero_rotHeight_of_lt {p q : Word} (hlt : ∀ x ∈ p, x < p.length)
    (hx : XMoveAtZero p q) :
    (∃ m w, m + 2 ≤ w ∧ w + 2 < p.length ∧
      (∃ uv ∈ pairsAtZero p, samePair uv.1 uv.2 m (w + 1) = true) ∧
      (∃ uv ∈ pairsAtZero p, samePair uv.1 uv.2 (m + 1) w = true) ∧
      (∀ uv ∈ pairsAtZero p, validOtherPair m w uv.1 uv.2 = true)) →
    ∃ q', XMoveAtZero (rotHeight p) q' := by
  rintro ⟨m, w, hmw, hw2, ⟨⟨u1, v1⟩, hmem1, hsp1⟩, ⟨⟨u2, v2⟩, hmem2, hsp2⟩, hall⟩
  rcases hx with ⟨hodd, hge, _⟩
  let N := p.length
  have hlen : (rotHeight p).length = N := rotHeight_length p
  refine ⟨_, by rw [hlen]; exact hodd, by rw [hlen]; omega, m + 1, w + 1, by omega, by rw [hlen]; omega, ?_, ?_, ?_, rfl⟩
  · refine ⟨((u1 + 1) % N, (v1 + 1) % N), ?_, ?_⟩
    · unfold rotHeight
      rw [pairsAtZero_map, List.mem_map]
      exact ⟨(u1, v1), hmem1, rfl⟩
    · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp1 ⊢
      rcases hsp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
      · right; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  · refine ⟨((u2 + 1) % N, (v2 + 1) % N), ?_, ?_⟩
    · unfold rotHeight
      rw [pairsAtZero_map, List.mem_map]
      exact ⟨(u2, v2), hmem2, rfl⟩
    · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp2 ⊢
      rcases hsp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
      · right; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  · intro uv huv
    unfold rotHeight at huv
    rw [pairsAtZero_map, List.mem_map] at huv
    rcases huv with ⟨⟨u, v⟩, huv_mem, rfl⟩
    have hval := hall (u, v) huv_mem
    have hup := (mem_pairsAtZero_mem huv_mem).1
    have hvp := (mem_pairsAtZero_mem huv_mem).2
    have huN : u < N := hlt u hup
    have hvN : v < N := hlt v hvp
    simp only [validOtherPair, samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hval ⊢
    rcases hval with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | heq)
    · left; left; left; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
    · left; left; right; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
    · left; right; left; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
    · left; right; right; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
    · right
      simp only [decide_eq_true_eq] at heq ⊢
      have hsub : ∀ z, z < N →
          decide (m + 1 + 2 ≤ (z + 1) % N ∧ (z + 1) % N ≤ w + 1 - 1) =
          decide (m + 2 ≤ z ∧ z ≤ w - 1) := by
        intro z hz
        by_cases hzN : z + 1 < N
        · rw [Nat.mod_eq_of_lt hzN]
          by_cases h1' : m + 2 ≤ z ∧ z ≤ w - 1 <;> simp [h1'] <;> omega
        · have hz_eq : z = N - 1 := by omega
          subst hz_eq
          rw [show N - 1 + 1 = N by omega, Nat.mod_self]
          simp; omega
      rw [hsub u huN, hsub v hvN, heq]

theorem xMoveAtZero_rotHeightInv_of_pos {p : Word} (hodd : p.length % 2 = 1) (hge : p.length ≥ 5)
    (hlt : ∀ x ∈ p, x < p.length)
    (m w : Nat) (hm1 : 1 ≤ m) (hmw : m + 2 ≤ w) (hwN : w + 1 < p.length)
    (h1 : ∃ uv ∈ pairsAtZero p, samePair uv.1 uv.2 m (w + 1) = true)
    (h2 : ∃ uv ∈ pairsAtZero p, samePair uv.1 uv.2 (m + 1) w = true)
    (hall : ∀ uv ∈ pairsAtZero p, validOtherPair m w uv.1 uv.2 = true) :
    ∃ q', XMoveAtZero (p.map (fun x => (x + (p.length - 1)) % p.length)) q' := by
  let N := p.length
  let p' := p.map (fun x => (x + (N - 1)) % N)
  have hlen : p'.length = N := by simp [p', N]
  have hmod_sub : ∀ z, 1 ≤ z → z < N → (z + (N - 1)) % N = z - 1 := by
    intro z hz1 hzN
    have h1' : z + (N - 1) = N + (z - 1) := by omega
    rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rcases h1 with ⟨⟨u1, v1⟩, hmem1, hsp1⟩
  rcases h2 with ⟨⟨u2, v2⟩, hmem2, hsp2⟩
  refine ⟨_, by rw [hlen]; exact hodd, by rw [hlen]; omega, m - 1, w - 1, by omega, by rw [hlen]; omega, ?_, ?_, ?_, rfl⟩
  · refine ⟨((u1 + (N - 1)) % N, (v1 + (N - 1)) % N), ?_, ?_⟩
    · change ((u1 + (N - 1)) % N, (v1 + (N - 1)) % N) ∈ pairsAtZero p'
      rw [pairsAtZero_map, List.mem_map]
      exact ⟨(u1, v1), hmem1, rfl⟩
    · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp1 ⊢
      rcases hsp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨hmod_sub _ hm1 (by omega), by rw [hmod_sub _ (by omega) hwN]; omega⟩
      · right; exact ⟨by rw [hmod_sub _ (by omega) hwN]; omega, hmod_sub _ hm1 (by omega)⟩
  · refine ⟨((u2 + (N - 1)) % N, (v2 + (N - 1)) % N), ?_, ?_⟩
    · change ((u2 + (N - 1)) % N, (v2 + (N - 1)) % N) ∈ pairsAtZero p'
      rw [pairsAtZero_map, List.mem_map]
      exact ⟨(u2, v2), hmem2, rfl⟩
    · simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp2 ⊢
      rcases hsp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨by rw [hmod_sub _ (by omega) (by omega)]; omega, hmod_sub _ (by omega) (by omega)⟩
      · right; exact ⟨hmod_sub _ (by omega) (by omega), by rw [hmod_sub _ (by omega) (by omega)]; omega⟩
  · intro uv huv
    change uv ∈ pairsAtZero p' at huv
    rw [pairsAtZero_map, List.mem_map] at huv
    rcases huv with ⟨⟨u, v⟩, huv_mem, rfl⟩
    have hval := hall (u, v) huv_mem
    have huN : u < N := hlt u (mem_pairsAtZero_mem huv_mem).1
    have hvN : v < N := hlt v (mem_pairsAtZero_mem huv_mem).2
    simp only [validOtherPair, samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hval ⊢
    rcases hval with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | heq)
    · left; left; left; exact ⟨hmod_sub _ hm1 (by omega), by rw [hmod_sub _ (by omega) hwN]; omega⟩
    · left; left; right; exact ⟨by rw [hmod_sub _ (by omega) hwN]; omega, hmod_sub _ hm1 (by omega)⟩
    · left; right; left; exact ⟨by rw [hmod_sub _ (by omega) (by omega)]; omega, hmod_sub _ (by omega) (by omega)⟩
    · left; right; right; exact ⟨hmod_sub _ (by omega) (by omega), by rw [hmod_sub _ (by omega) (by omega)]; omega⟩
    · right
      simp only [decide_eq_true_eq] at heq ⊢
      have hsub : ∀ z, z < N →
          decide (m - 1 + 2 ≤ (z + (N - 1)) % N ∧ (z + (N - 1)) % N ≤ w - 1 - 1) =
          decide (m + 2 ≤ z ∧ z ≤ w - 1) := by
        intro z hz
        by_cases hz0 : z = 0
        · subst hz0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          have : ¬ (N - 1 ≤ w - 1 - 1) := by omega
          have : ¬ (m + 2 ≤ 0 ∧ 0 ≤ w - 1) := by omega
          simp; omega
        · rw [hmod_sub z (by omega) hz]
          by_cases h1' : m + 2 ≤ z ∧ z ≤ w - 1 <;> simp [h1'] <;> omega
      rw [hsub u huN, hsub v hvN, heq]

end HardPetal
