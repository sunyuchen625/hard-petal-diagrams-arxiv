import HardPetal.FigureEightLayers
import HardPetal.PathComposition

namespace HardPetal.FigureEight

open Layers

private def InLayer (s : Layer) (p : Word) := ∃ u ∈ s.toList, CyclicEq u p

private theorem inLayer_of_check {s : Layer} {p : Word} (h : s.contains (fromZero p) = true) :
    InLayer s p :=
  ⟨_, Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp h), cyclicEq_symm ⟨_, rfl⟩⟩

private theorem inLayer_rotate {s : Layer} {p q : Word} (hp : InLayer s p) (h : CyclicEq p q) :
    InLayer s q := by
  obtain ⟨u, hu, hc⟩ := hp
  exact ⟨u, hu, cyclicEq_trans hc h⟩

private theorem closed_at {s : Layer} {n : Nat} (hs : closed s (n+1) = true) {u : Word} (hu : u ∈ s.toList) :
    n+1 ≤ u.length ∧ ∀ v ∈ successors u, InLayer s v := by
  have h := List.all_eq_true.mp hs u hu
  simp only [Bool.and_eq_true] at h
  obtain ⟨hm, hc⟩ := h
  exact ⟨of_decide_eq_true hm, fun v hv => inLayer_of_check (List.all_eq_true.mp hc v hv)⟩

private theorem stays_step {s : Layer} {n : Nat} (hs : closed s (n+1) = true) {p q : Word} (hp : InLayer s p)
    (hm : StepM p q) (hle : q.length ≤ p.length) : InLayer s q := by
  obtain ⟨u, hu, k, rfl⟩ := hp
  obtain ⟨hlen, next⟩ := closed_at hs hu
  have atCut {v} (hv : v ∈ deleteAt (rotPos k u) ++ exchangeAt (rotPos k u)) : InLayer s v := by
    apply next
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨k % u.length, List.mem_range.mpr (Nat.mod_lt _ (by omega)),
      by simpa only [rotPos_mod] using hv⟩
  cases hm with
  | cyclic hc => exact ⟨u, hu, cyclicEq_trans ⟨k, rfl⟩ hc⟩
  | rot =>
    rw [rotHeight_rotPos]
    exact inLayer_rotate (next _ (by simp [successors])) ⟨k, rfl⟩
  | sym =>
    exact inLayer_rotate (next _ (by simp [successors])) (cyclicEq_symm (symWord_rotPos k u))
  | tPlus ins =>
    obtain ⟨j,m,rev,hj,_,rfl⟩ := ins
    rw [tPlusAt_length _ _ _ _ hj] at hle
    omega
  | tMinus hd => exact atCut (List.mem_append_left _ (deleteAt_spec.mpr hd))
  | xMove hx => exact atCut (List.mem_append_right _ (exchangeAt_spec.mpr hx))

private theorem stays {s : Layer} {n : Nat} (hs : closed s (n+1) = true) {p q : Word}
    (hp : InLayer s p) (seg : ReachableNonincreasing p q) : InLayer s q := by
  induction seg with
  | refl => exact hp
  | step hm hle _ ih => exact ih (stays_step hs hp hm hle)

private theorem enters {s t : Layer} {n : Nat} (hs : closed s (n+1) = true) (link : linked s t = true)
    {p q : Word} (hp : InLayer s p) (step : TPlusStep p q) : InLayer t q := by
  obtain ⟨u, hu, k, rfl⟩ := hp
  obtain ⟨j,m,rev,hj,hm,rfl⟩ := step
  simp only [rotPos_length] at hj hm
  have hlen := (closed_at hs hu).1
  obtain ⟨i, hi, hc⟩ := tPlusAt_rotPos_cyclicEq_gen u (by omega) k j m hj rev
  have hv : tPlusAt u i m rev ∈ insertions u := by
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr
      ⟨m, List.mem_range.mpr (by omega), ?_⟩⟩
    cases rev <;> simp
  exact inLayer_rotate (inLayer_of_check (List.all_eq_true.mp (List.all_eq_true.mp link u hu) _ hv))
    (cyclicEq_symm hc)

/-- The three finite layers, indexed by the exact number of insertions. -/
def insertionLayer : Fin 3 → Layer
  | 0 => s₀
  | 1 => s₁
  | 2 => s₂

private theorem in_census (i : Fin 3) : insertionLayer i ∈ [s₀, s₁, s₂] := by
  match i with
  | 0 => exact List.mem_cons_self
  | 1 => exact List.mem_cons_of_mem _ List.mem_cons_self
  | 2 => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem cyclic_segment {p q : Word} (h : CyclicEq p q) : ReachableNonincreasing p q :=
  .step (.cyclic h) (Nat.le_of_eq (cyclicEq_length h).symm) (.refl q)

private theorem append_insertion {B k : Nat} {p q r : Word} (h : ReachableWithInsertions B k p q)
    (ins : TPlusStep q r) (hr : r.length ≤ B) : ReachableWithInsertions B (k + 1) p r := by
  induction h with
  | finish hp seg => exact .insert hp seg ins (.finish hr (.refl r))
  | insert hp seg move _ ih => exact .insert hp seg move (ih ins)

private theorem successor_segment {p v : Word} (hv : v ∈ successors p) :
    ReachableNonincreasing p (fromZero v) := by
  have last : ReachableNonincreasing v (fromZero v) := cyclic_segment ⟨_, rfl⟩
  simp only [successors, List.mem_cons, List.mem_flatMap, List.mem_append] at hv
  rcases hv with rfl | rfl | ⟨j, _, hd | hx⟩
  · exact .step .rot (by simp) last
  · exact .step .sym (by simp) last
  · have h := deleteAt_spec.mp hd
    have hl := tMinusAtHead_length h
    exact .step (.cyclic ⟨j, rfl⟩) (by simp) (.step (.tMinus h) (by omega) last)
  · have h := exchangeAt_spec.mp hx
    exact .step (.cyclic ⟨j, rfl⟩) (by simp) (.step (.xMove h) (Nat.le_of_eq (xMoveAtZero_length h)) last)

private theorem insertion_step {p v : Word} (hv : v ∈ insertions p) : TPlusStep p v := by
  simp only [insertions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  obtain ⟨j, hj, m, hm, h | h⟩ := hv
  · exact ⟨j, m, false, by omega, by omega, h⟩
  · exact ⟨j, m, true, by omega, by omega, h⟩

private theorem end_le_cap {B : Nat} {p q : Word} (h : ReachableBounded B p q) : q.length ≤ B := by
  induction h with
  | refl _ hp => exact hp
  | step _ _ _ _ _ _ ih => exact ih

/-- Every state placed in the worklist has a path with the specified insertion count. -/
private theorem generated (i : Fin 3) : ∀ p ∈ insertionLayer i, ReachableWithInsertions 13 i.val f p := by
  have keep {k p} (hp : ReachableWithInsertions 13 k f p) (v) (hv : v ∈ successors p) :=
    hp.append_nonincreasing (successor_segment hv)
  have initial : ∀ p ∈ s₀, ReachableWithInsertions 13 0 f p :=
    initial_induction (.finish (by decide) (.refl f)) fun _ => keep
  have next {s : Layer} {k : Nat} (hk : k < 2) (prev : ∀ p ∈ s, ReachableWithInsertions 13 k f p) :
      ∀ p ∈ nextLayer s, ReachableWithInsertions 13 (k + 1) f p := by
    apply next_induction _ (fun _ => keep)
    intro p hp v hv
    have path := prev p hp
    have bound := end_le_cap path.bounded_by_count
    change p.length ≤ 9 + 2*k at bound
    have ins := insertion_step hv
    have len : v.length = p.length + 2 := by
      obtain ⟨j,m,rev,hj,_,rfl⟩ := ins
      exact tPlusAt_length _ _ _ _ hj
    exact (append_insertion path ins (by omega)).append_nonincreasing (cyclic_segment ⟨_, rfl⟩)
  have one := next (by decide : 0 < 2) initial
  match i with
  | 0 => exact initial
  | 1 => exact one
  | 2 => exact next (by decide : 1 < 2) one

private theorem covers {B : Nat} (i : Fin 3) {q : Word}
    (path : ReachableWithInsertions B i.val f q) : InLayer (insertionLayer i) q := by
  obtain ⟨hf, c₀, c₁, c₂, link₀, link₁⟩ := checked
  have finish {s : Layer} (cs : closed s = true) {p : Word} (hp : InLayer s p)
      (h : ReachableWithInsertions B 0 p q) : InLayer s q := by
    cases h with | finish _ seg => exact stays cs hp seg
  have advance {P : Prop} {s t : Layer} {k : Nat} (cs : closed s = true) (link : linked s t = true)
      (tail : ∀ {v}, InLayer t v → ReachableWithInsertions B k v q → P) {p : Word}
      (hp : InLayer s p) (h : ReachableWithInsertions B (k+1) p q) : P := by
    cases h with | insert _ seg ins rest => exact tail (enters cs link (stays cs hp seg) ins) rest
  have start := inLayer_of_check hf
  match i with
  | 0 => exact finish c₀ start path
  | 1 => exact advance c₀ link₀ (finish c₁) start path
  | 2 => exact advance c₀ link₀ (fun hp => advance c₁ link₁ (finish c₂) hp) start path

/-- Rotating a petal word to its unique zero recovers the same representative at every cut. -/
private theorem normalize_cyclic {u q : Word} (hu : IsPetalWord u) (first : u.head? = some 0)
    (hc : CyclicEq u q) : fromZero q = u := by
  obtain ⟨k, rfl⟩ := hc
  have hv := hu.rotPos k
  have zeroMem := hv.perm_range.mem_iff.mpr (List.mem_range.mpr hv.2.1 : 0 ∈ List.range _)
  let j := (rotPos k u).idxOf 0
  have hj : j < (rotPos k u).length := List.idxOf_lt_length_of_mem zeroMem
  have hz : (rotPos k u)[j] = 0 := List.getElem_idxOf hj
  rw [rotPos_getElem hu.2.1] at hz
  have hi := hu.nodup.idxOf_getElem ((j + k) % u.length) (Nat.mod_lt _ hu.2.1)
  rw [hz] at hi
  have hzero : u.idxOf 0 = 0 := by
    obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp first
    simp
  change rotPos j (rotPos k u) = u
  rw [rotPos_add, ← rotPos_mod, ← hi, hzero, rotPos_zero]

/-- Every counted path, at any cap, is represented in its layer. -/
theorem path_mem_layer {B : Nat} (i : Fin 3) {q : Word}
    (path : ReachableWithInsertions B i.val f q) : fromZero q ∈ insertionLayer i := by
  obtain ⟨u, hu, hc⟩ := covers i path
  have mem := Std.HashSet.mem_toList.mp hu
  have valid := (generated i u mem).bounded.preserves_isPetalWord
    ((isPetalWordB_true_iff f).mp (by decide))
  rwa [normalize_cyclic valid (census_members (in_census i) mem).1 hc]

/-- Equality of the finite layer and the reachable cyclic words, for an arbitrary basepoint. -/
theorem layer_exact (i : Fin 3) (q : Word) :
    fromZero q ∈ insertionLayer i ↔ ReachableWithInsertions 13 i.val f q :=
  ⟨fun h => (generated i _ h).append_nonincreasing (cyclic_segment (cyclicEq_symm ⟨_, rfl⟩)),
    path_mem_layer i⟩

theorem representative_exact (i : Fin 3) (q : Word) :
    q ∈ insertionLayer i ↔ q.head? = some 0 ∧ ReachableWithInsertions 13 i.val f q := by
  constructor
  · intro h
    exact ⟨(census_members (in_census i) h).1, generated i q h⟩
  · rintro ⟨first, path⟩
    obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp first
    simpa [fromZero, rotPos_zero] using path_mem_layer i path

theorem census_other_lengths (i : Fin 3) {n : Nat} (hn : n ∉ [9, 11, 13]) :
    countAt (insertionLayer i) n = 0 := by
  apply List.countP_eq_zero.mpr
  intro p hp eq
  exact hn (beq_iff_eq.mp eq ▸ (census_members (in_census i) (Std.HashSet.mem_toList.mp hp)).2)

/-- The final insertion divides a counted path into a counted prefix and a nonincreasing suffix. -/
private theorem split_last {B k : Nat} {p q : Word} (h : ReachableWithInsertions B (k+1) p q) :
    ∃ u v, ReachableWithInsertions B k p u ∧ TPlusStep u v ∧
      v.length ≤ B ∧ ReachableNonincreasing v q := by
  induction k generalizing p with
  | zero =>
    cases h with
    | insert hp seg ins tail =>
      cases tail with
      | finish hv rest => exact ⟨_, _, .finish hp seg, ins, hv, rest⟩
  | succ k ih =>
    cases h with
    | insert hp seg ins tail =>
      obtain ⟨u, v, before, last, hv, rest⟩ := ih tail
      exact ⟨u, v, .insert hp seg ins before, last, hv, rest⟩

private theorem capped_generated {s : Layer} {k : Nat}
    (prior : ∀ p ∈ s, ReachableWithInsertions 13 k f p) :
    ∀ p ∈ nextLayer (eligible s), ReachableWithInsertions 13 (k+1) f p := by
  refine next_induction (s := eligible s) (P := ReachableWithInsertions 13 (k+1) f) ?_ ?_
  · intro p hp v hv
    obtain ⟨hm, room⟩ := mem_eligible.mp hp
    have ins := insertion_step hv
    have bound : v.length ≤ 13 := by
      obtain ⟨j, m, rev, hj, _, rfl⟩ := ins
      rwa [tPlusAt_length _ _ _ _ hj]
    exact (append_insertion (prior p hm) ins bound).append_nonincreasing (cyclic_segment ⟨_, rfl⟩)
  · intro p hp v hv
    exact hp.append_nonincreasing (successor_segment hv)

private theorem supported_member {s : Layer}
    (reps : (s.toList.all fun p => p.head? == some 0 && [7,9,11,13].contains p.length) = true)
    {p : Word} (hp : p ∈ s) : p.head? = some 0 ∧ p.length ∈ [7,9,11,13] := by
  have h := List.all_eq_true.mp reps p (Std.HashSet.mem_toList.mpr hp)
  simpa only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] using h

private theorem count_off_support {s : Layer}
    (reps : (s.toList.all fun p => p.head? == some 0 && [7,9,11,13].contains p.length) = true)
    {n : Nat} (hn : n ∉ [7,9,11,13]) : countAt s n = 0 := by
  apply List.countP_eq_zero.mpr
  intro p hp eq
  exact hn (beq_iff_eq.mp eq ▸ (supported_member reps (Std.HashSet.mem_toList.mp hp)).2)

theorem third_other_lengths {n : Nat} (hn : n ∉ [7,9,11,13]) : countAt s₃ n = 0 :=
  count_off_support third_checked.2.2.2.1 hn

theorem fourth_other_lengths {n : Nat} (hn : n ∉ [7,9,11,13]) : countAt s₄ n = 0 :=
  count_off_support fourth_checked.2.2.2.1 hn

private theorem capped_layer_exact {s : Layer} {k m : Nat}
    (prior : ∀ p ∈ s, ReachableWithInsertions 13 k f p)
    (covered : ∀ {q}, ReachableWithInsertions 13 k f q → fromZero q ∈ s)
    (cs : closed (eligible s) (m+1) = true) (link : linked (eligible s) (nextLayer (eligible s)) = true)
    (ct : closed (nextLayer (eligible s)) 7 = true)
    (reps : ((nextLayer (eligible s)).toList.all fun p =>
      p.head? == some 0 && [7,9,11,13].contains p.length) = true)
    (q : Word) : fromZero q ∈ nextLayer (eligible s) ↔ ReachableWithInsertions 13 (k+1) f q := by
  have gen := capped_generated prior
  constructor
  · intro h
    exact (gen _ h).append_nonincreasing (cyclic_segment (cyclicEq_symm ⟨_, rfl⟩))
  · intro path
    obtain ⟨u, v, before, ins, bound, rest⟩ := split_last path
    have room : (fromZero u).length + 2 ≤ 13 := by
      obtain ⟨j, m, rev, hj, _, rfl⟩ := ins
      simpa only [fromZero, rotPos_length, tPlusAt_length _ _ _ _ hj] using bound
    have source := inLayer_of_check (Std.HashSet.contains_iff_mem.mpr
      (mem_eligible.mpr ⟨covered before, room⟩))
    obtain ⟨a, ha, hc⟩ := stays ct (enters cs link source ins) rest
    have mem := Std.HashSet.mem_toList.mp ha
    have valid := (gen a mem).bounded.preserves_isPetalWord ((isPetalWordB_true_iff f).mp (by decide))
    rwa [normalize_cyclic valid (supported_member reps mem).1 hc]

theorem third_layer_exact (q : Word) :
    fromZero q ∈ s₃ ↔ ReachableWithInsertions 13 3 f q := by
  obtain ⟨cs, link, ct, reps, _, _⟩ := third_checked
  exact capped_layer_exact (s := s₂) (generated (2 : Fin 3)) (path_mem_layer (2 : Fin 3)) cs link ct reps q

theorem fourth_layer_exact (q : Word) :
    fromZero q ∈ s₄ ↔ ReachableWithInsertions 13 4 f q := by
  obtain ⟨cs, link, ct, reps, _, _⟩ := fourth_checked
  have gen := capped_generated (s := s₂) (generated (2 : Fin 3))
  exact capped_layer_exact (s := s₃) gen (fun h => (third_layer_exact _).mpr h) cs link ct reps q

theorem third_seven_exact (q : Word) :
    (q.length = 7 ∧ ReachableWithInsertions 13 3 f q) ↔ fromZero q ∈ sevenEndpoints := by
  obtain ⟨_, _, _, _, _, words⟩ := third_checked
  rw [← third_layer_exact, ← words.mem_iff]
  simp only [List.mem_filter, Std.HashSet.mem_toList, beq_iff_eq,
    show (fromZero q).length = q.length from rotPos_length _ _, and_comm]

theorem third_seven_orbit (q : Word) :
    (q.length = 7 ∧ ReachableWithInsertions 13 3 f q) ↔ fromZero q ∈ dihedralMembers target :=
  (third_seven_exact q).trans endpoint_orbit.mem_iff

theorem fourth_seven_orbits (q : Word) :
    (q.length = 7 ∧ ReachableWithInsertions 13 4 f q) ↔
      fromZero q ∈ dihedralMembers target ∨ fromZero q ∈ dihedralMembers newSevenRep := by
  obtain ⟨_, _, _, _, _, words⟩ := fourth_checked
  rw [← List.mem_append, ← fourth_layer_exact, ← words.mem_iff]
  simp only [List.mem_filter, Std.HashSet.mem_toList, beq_iff_eq,
    show (fromZero q).length = q.length from rotPos_length _ _, and_comm]

private theorem newTail : ReachableNonincreasing (tPlusAt target 0 0 true) newSevenRep :=
  .of_transcript [.rot, .sym, .cyc 8, .xMove 4 7, .cyc 6, .tMinus, .cyc 2] (by decide)

/-- This existence assertion needs only the two paths, not a census of the layers. -/
theorem fourth_reaches_new_rep :
    ReachableWithInsertions 13 4 f newSevenRep ∧ fromZero newSevenRep ∉ dihedralMembers target := by
  have h := append_insertion (r := tPlusAt target 0 0 true) f_three_insertions
    ⟨0, 0, true, by decide, by decide, rfl⟩ (by decide)
  exact ⟨h.append_nonincreasing newTail, by decide⟩

/-- A fourth insertion at the old endpoint reaches the new orbit using at most nine petals. -/
theorem target_to_new_rep : ReachableWithInsertions 9 1 target newSevenRep := by
  refine .insert (u := target) (v := tPlusAt target 0 0 true) (by decide) (.refl _)
    ⟨0, 0, true, by decide, by decide, rfl⟩ (.finish (by decide) ?_)
  exact newTail

theorem f_requires_three {B k : Nat} {q : Word} (hq : q.length = 7)
    (path : ReachableWithInsertions B k f q) : 3 ≤ k := by
  by_cases hk : k < 3
  · let i : Fin 3 := ⟨k, hk⟩
    have hm := (census_members (in_census i) (path_mem_layer i path)).2
    simp [fromZero, hq] at hm
  · omega

theorem min_insertions_chain :
    HasMinInsertions 13 f (fun q => q.length = 7) 3 ∧
    HasMinInsertions 13 f₁ (fun q => q.length = 7) 2 ∧
    HasMinInsertions 13 start (fun q => q.length = 7) 1 := by
  refine ⟨⟨⟨target, rfl, f_three_insertions⟩, fun hq path => f_requires_three hq path⟩,
    ⟨⟨target, rfl, f₁_two_insertions⟩, ?_⟩,
    ⟨⟨target, rfl, one_insertion_reduction⟩, fun hq path => seven_requires_insertion hq path⟩⟩
  intro k q hq path
  have h := f_requires_three hq (.insert (B := 13) (by decide) (.refl f) first_step path)
  omega

private def rotHIter : Nat → Word → Word
  | 0, p => p
  | k + 1, p => rotHeight (rotHIter k p)

def namedEndpoints : List Word :=
  (List.range 7).map fun j => fromZero (rotHIter j target)

/-- Exact Supplement S1 indexing of the seven-petal endpoints `q_0, …, q_6`:
    each `q_j` is the zero-initial representative of `R^j q`, all seven are distinct,
    they match `sevenEndpoints` as a set, and `fromZero (symWord target) = q_6`. -/
theorem sevenEndpoints_named_list :
    namedEndpoints =
      [[0,2,4,1,6,3,5], [0,4,6,1,3,5,2], [0,2,4,6,3,1,5], [0,4,2,6,1,3,5],
       [0,2,4,6,1,5,3], [0,2,6,4,1,3,5], [0,5,2,4,6,1,3]] ∧
    namedEndpoints.Nodup ∧
    namedEndpoints.Perm sevenEndpoints ∧
    fromZero (symWord target) = namedEndpoints[6]! := by
  decide

end HardPetal.FigureEight
