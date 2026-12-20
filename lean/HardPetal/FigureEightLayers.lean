import HardPetal.FigureEight
import Std.Data.HashSet.Lemmas
import HardPetal.Lanes.Census

namespace HardPetal.FigureEight.Layers

abbrev Layer := Std.HashSet Word

def successors (p : Word) : List Word :=
  rotHeight p :: symWord p :: (List.range p.length).flatMap fun j =>
    let v := rotPos j p
    deleteAt v ++ exchangeAt v

def insertions (p : Word) : List Word :=
  (List.range p.length).flatMap fun j => (List.range (p.length + 1)).flatMap fun m =>
    [tPlusAt p j m false, tPlusAt p j m true]

private def closeLoop : Nat → List Word → Layer → Layer
  | 0, _, seen | _ + 1, [], seen => seen
  | fuel + 1, p :: todo, seen =>
    let (s, ws) := (successors p).foldl (fun (s, ws) v =>
      let u := fromZero v
      if s.contains u then (s, ws) else (s.insert u, u :: ws)) (seen, todo)
    closeLoop fuel ws s

/-- The checked closure predicates below certify that the worklist budget suffices. -/
private def close (seeds : Layer) := closeLoop 440000 seeds.toList seeds

def nextLayer (s : Layer) := close (s.fold (fun (acc : Layer) p =>
  (insertions p).foldl (fun t v => t.insert (fromZero v)) acc) ∅)

def s₀ := close ({f} : Layer)
def s₁ := nextLayer s₀
def s₂ := nextLayer s₁

private theorem insert_preserves {P : Word → Prop} {s : Layer} {p : Word}
    (hs : ∀ u ∈ s, P u) (hp : P p) : ∀ u ∈ s.insert p, P u := by
  intro u hu
  rcases Std.HashSet.mem_insert.mp hu with eq | old
  · exact (beq_iff_eq.mp eq) ▸ hp
  · exact hs u old

private theorem closeLoop_preserves {P : Word → Prop}
    (step : ∀ p, P p → ∀ v ∈ successors p, P (fromZero v))
    (fuel : Nat) (todo : List Word) (seen : Layer)
    (hs : ∀ u ∈ seen, P u) (ht : ∀ u ∈ todo, P u) : ∀ u ∈ closeLoop fuel todo seen, P u := by
  induction fuel generalizing todo seen with
  | zero => exact hs
  | succ fuel ih =>
    cases todo with
    | nil => exact hs
    | cons p todo =>
      let good (state : Layer × List Word) :=
        (∀ u ∈ state.1, P u) ∧ (∀ u ∈ state.2, P u)
      have base : good (seen, todo) := ⟨hs, fun u hu => ht u (List.mem_cons_of_mem _ hu)⟩
      unfold closeLoop
      generalize heq : List.foldl _ (seen, todo) (successors p) = state
      obtain ⟨s, ws⟩ := state
      have h : good (s, ws) := by
        rw [← heq]
        apply List.foldlRecOn (motive := good) _ _ base
        rintro ⟨s, ws⟩ old v hv
        have hnew := step p (ht p List.mem_cons_self) v hv
        change good (if s.contains (fromZero v) then (s, ws) else (s.insert (fromZero v), fromZero v :: ws))
        split
        · exact old
        · exact ⟨insert_preserves old.1 hnew, by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | prev
            · exact hnew
            · exact old.2 u prev⟩
      exact ih ws s h.1 h.2

private theorem close_preserves {P : Word → Prop} {s : Layer}
    (hs : ∀ u ∈ s, P u) (step : ∀ p, P p → ∀ v ∈ successors p, P (fromZero v)) :
    ∀ u ∈ close s, P u :=
  closeLoop_preserves step _ _ _ hs fun u hu => hs u (Std.HashSet.mem_toList.mp hu)

theorem initial_induction {P : Word → Prop} (hf : P f)
    (step : ∀ p, P p → ∀ v ∈ successors p, P (fromZero v)) : ∀ u ∈ s₀, P u := by
  apply close_preserves (s := {f}) _ step
  exact insert_preserves (s := ∅) (by simp) hf

theorem next_induction {s : Layer} {P : Word → Prop}
    (seed : ∀ p ∈ s, ∀ v ∈ insertions p, P (fromZero v))
    (step : ∀ p, P p → ∀ v ∈ successors p, P (fromZero v)) : ∀ u ∈ nextLayer s, P u := by
  apply close_preserves _ step
  rw [Std.HashSet.fold_eq_foldl_toList]
  let good (t : Layer) := ∀ u ∈ t, P u
  apply List.foldlRecOn (motive := good) _ _ (by simp [good])
  intro t ht p hp
  apply List.foldlRecOn (motive := good) _ _ ht
  intro acc hacc v hv
  exact insert_preserves hacc (seed p (Std.HashSet.mem_toList.mp hp) v hv)

def closed (s : Layer) (minimum : Nat := 9) : Bool := s.toList.all fun p =>
  decide (minimum ≤ p.length) && (successors p).all fun v => s.contains (fromZero v)

def linked (s t : Layer) : Bool := s.toList.all fun p =>
  (insertions p).all fun v => t.contains (fromZero v)

private def certificate :=
  s₀.contains (fromZero f) && (closed s₀ && (closed s₁ && (closed s₂ &&
    (linked s₀ s₁ && linked s₁ s₂))))

def countAt (s : Layer) (n : Nat) := s.toList.countP fun p => p.length == n

def censusRow (s : Layer) := [9, 11, 13].map (countAt s)

private def census :=
  ([s₀, s₁, s₂].map censusRow == [[9, 0, 0], [9, 1584, 0], [9, 1628, 240786]]) &&
  [s₀, s₁, s₂].all fun s => s.toList.all fun p =>
    p.head? == some 0 && [9, 11, 13].contains p.length

open HardPetal.Lanes

/-! A proof about the original queue, including the counter. The
certificate supplies a closed finite set with a strictly ranked path
back to the seeds for every row. Its size bounds the fuel actually used. -/
private theorem equations : Rules closeLoop successors := by
  constructor
  · intro todo s; rw [closeLoop]
  · intro n s; rw [closeLoop]
  · intro n p todo s; rw [closeLoop]; rfl

private theorem all_next : ExactNext successors := by
  intro p q
  have step : successors p = rotHeight p :: symWord p ::
      (List.range p.length).flatMap (fun j =>
        let v := rotPos j p
        deleteAt v ++ exchangeAt v) := rfl
  simp only [Follows,step,List.mem_cons,List.mem_flatMap,List.mem_range,List.mem_append,
    deleteAt_spec,exchangeAt_spec]
  constructor
  · rintro (rfl|rfl|⟨j,hj,v,hv,rfl⟩)
    · exact ⟨_,.inl rfl,rfl⟩
    · exact ⟨_,.inr (.inl rfl),rfl⟩
    · exact ⟨_,.inr (.inr ⟨j,hj,hv⟩),rfl⟩
  · rintro ⟨v,(rfl|rfl|⟨j,hj,hv⟩),rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨j,hj,v,hv,rfl⟩)

private theorem all_plus : ExactPlus insertions := by
  intro p q
  have step : insertions p = (List.range p.length).flatMap (fun j =>
      (List.range (p.length + 1)).flatMap (fun m =>
        [tPlusAt p j m false, tPlusAt p j m true])) := rfl
  simp only [Inserted,step,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,
    or_false,Nat.lt_succ_iff]
  constructor
  · rintro ⟨j,m,r,hj,hm,rfl⟩
    refine ⟨_,⟨j,hj,m,hm,?_⟩,rfl⟩
    cases r <;> simp
  · rintro ⟨v,⟨j,hj,m,hm,h|h⟩,rfl⟩
    · exact ⟨j,m,false,hj,hm,by rw [h]⟩
    · exact ⟨j,m,true,hj,hm,by rw [h]⟩

private theorem id₀ : Identifies s₀ b0 := by
  apply identify c0 equations all_next (fuel:=440000) (s:={f}) (by decide +kernel)
  · intro p hp
    change p∈(∅ : Layer).insert f at hp
    rcases Std.HashSet.mem_insert.mp hp with e|e
    · exact (beq_iff_eq.mp e) ▸ containsSeed
    · simp at e
  · simp
  · simp [Book.inputs,emptyBook]

private theorem all_inputs {s : Layer} {b : Book} (h : Identifies s b) (z : b.d.size=0) :
    ∀ p, p∈s ↔ p∈b.inputs := by
  have d : b.d.words=[] := List.length_eq_zero_iff.mp ((Table.length _).trans z)
  intro p
  rw [h]
  simp only [Book.inputs,Book.words,d,List.append_nil]

private theorem id₁ : Identifies s₁ b1 :=
  identify_next equations all_next all_plus c1 l1 (fuel:=440000)
    (by decide +kernel) (all_inputs id₀ rfl)
private theorem id₂ : Identifies s₂ b2 :=
  identify_next equations all_next all_plus c2 l2 (fuel:=440000)
    (by decide +kernel) (all_inputs id₁ rfl)

private theorem linking {s t : Layer} {a b : Book}
    (m : ∀ p, p∈s ↔ p∈a.inputs) (n : Identifies t b) (e : Linked a b) :
    linked s t=true := by
  simp only [linked,List.all_eq_true,Std.HashSet.mem_toList,Std.HashSet.contains_iff_mem]
  exact fun p hp v hv => (n _).mpr (e.grow ((m p).mp hp) ((all_plus _ _).mpr ⟨v,hv,rfl⟩))

private theorem closure {s : Layer} {a b : Book} {init : Bool} {k : Nat}
    (m : Identifies s b) (c : Certified b a init)
    (lo : k≤7 ∨ (k≤9 ∧ b.a.size=0)) : closed s k=true := by
  simp only [closed,List.all_eq_true,Std.HashSet.mem_toList,Bool.and_eq_true,
    decide_eq_true_eq,Std.HashSet.contains_iff_mem]
  intro p hp
  have h := (m p).mp hp
  have w := (c.shape h).2
  exact ⟨by omega, fun v hv =>
    (m _).mpr (c.stable h ((all_next _ _).mpr ⟨v,hv,rfl⟩)).1⟩

private theorem members {s : Layer} {a b : Book} {init : Bool} (m : Identifies s b)
    (c : Certified b a init) :
    (s.toList.all fun p => p.head? == some 0 && [7,9,11,13].contains p.length)=true := by
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    List.mem_cons,List.not_mem_nil,or_false,Std.HashSet.mem_toList]
  intro p hp
  have z := c.shape ((m _).mp hp)
  exact ⟨z.1,by have := z.2; omega⟩

private theorem large_members {s : Layer} {a b : Book} {init : Bool} (m : Identifies s b)
    (c : Certified b a init) (z : b.a.size=0) :
    (s.toList.all fun p => p.head? == some 0 && [9,11,13].contains p.length)=true := by
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    List.mem_cons,List.not_mem_nil,or_false,Std.HashSet.mem_toList]
  intro p hp
  have w := c.shape ((m _).mp hp)
  exact ⟨w.1,by have := w.2; omega⟩

private theorem count_row {s : Layer} {a b : Book} {init : Bool} (m : Identifies s b)
    (c : Certified b a init) :
    censusRow s=[b.b.size,b.c.size,b.d.size] := by
  simp only [censusRow,List.map_cons,List.map_nil,countAt,m.count c]
  simp

private theorem count_full {s : Layer} {a b : Book} {init : Bool} (m : Identifies s b)
    (c : Certified b a init) :
    [7,9,11,13].map (countAt s)=[b.a.size,b.b.size,b.c.size,b.d.size] := by
  simp only [List.map_cons,List.map_nil,countAt,m.count c]
  simp

private theorem sevens {s : Layer} {a b : Book} {init : Bool} (m : Identifies s b)
    (c : Certified b a init) :
    (s.toList.filter fun p => p.length == 7).Perm b.a.words := by
  simpa using m.filter c 7

private theorem verified : (certificate && census) = true := by
  rw [Bool.and_eq_true]
  constructor
  · simp only [certificate,Bool.and_eq_true]
    exact ⟨Std.HashSet.contains_iff_mem.mpr ((id₀ _).mpr containsSeed),
      closure id₀ c0 (.inr ⟨by decide,rfl⟩),closure id₁ c1 (.inr ⟨by decide,rfl⟩),
      closure id₂ c2 (.inr ⟨by decide,rfl⟩),linking (all_inputs id₀ rfl) id₁ l1,
      linking (all_inputs id₁ rfl) id₂ l2⟩
  · simp only [census,Bool.and_eq_true,beq_iff_eq,List.map_cons,List.map_nil,
      count_row id₀ c0,count_row id₁ c1,count_row id₂ c2,List.all_cons,List.all_nil, and_true]
    exact ⟨rfl,large_members id₀ c0 rfl,large_members id₁ c1 rfl,large_members id₂ c2 rfl⟩

private theorem certificate_and_census : certificate = true ∧ census = true := by
  simpa only [Bool.and_eq_true] using verified

theorem checked : s₀.contains (fromZero f) = true ∧ closed s₀ = true ∧ closed s₁ = true ∧
    closed s₂ = true ∧ linked s₀ s₁ = true ∧ linked s₁ s₂ = true := by
  simpa only [certificate, Bool.and_eq_true] using certificate_and_census.1

theorem census_counts : [s₀, s₁, s₂].map censusRow =
    [[9, 0, 0], [9, 1584, 0], [9, 1628, 240786]] := by
  have h := certificate_and_census.2
  simp only [census, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem census_members {s : Layer} (hs : s ∈ [s₀, s₁, s₂]) {p : Word} (hp : p ∈ s) :
    p.head? = some 0 ∧ p.length ∈ [9, 11, 13] := by
  have h := certificate_and_census.2
  simp only [census, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact h.2 s hs p (Std.HashSet.mem_toList.mpr hp)

/-- Possible sources of an insertion under the thirteen-petal cap. -/
def eligible (s : Layer) := s.filter fun p => decide (p.length + 2 ≤ 13)

theorem mem_eligible {s : Layer} {p : Word} : p ∈ eligible s ↔ p ∈ s ∧ p.length + 2 ≤ 13 := by
  simp only [eligible, Std.HashSet.mem_filter, Std.HashSet.get_eq, decide_eq_true_eq, exists_prop]

def thirdSources := eligible s₂

theorem mem_thirdSources {p : Word} : p ∈ thirdSources ↔ p ∈ s₂ ∧ p.length + 2 ≤ 13 := mem_eligible

def s₃ := nextLayer thirdSources

def sevenEndpoints : List Word :=
  [[0,2,4,1,6,3,5], [0,2,4,6,1,5,3], [0,2,4,6,3,1,5], [0,2,6,4,1,3,5],
   [0,4,2,6,1,3,5], [0,4,6,1,3,5,2], [0,5,2,4,6,1,3]]

theorem endpoint_orbit : sevenEndpoints.Perm (dihedralMembers target) := by decide

private theorem eligible_inputs {s : Layer} {a b : Book} {init : Bool} (m : Identifies s b)
    (c : Certified b a init) : ∀ p, p∈eligible s ↔ p∈b.inputs := by
  intro p
  rw [mem_eligible,m,c.inputs]

private theorem eligible_closure {s : Layer} {a b : Book} {init : Bool} {k : Nat}
    (m : Identifies s b) (c : Certified b a init)
    (lo : k≤7 ∨ (k≤9 ∧ b.a.size=0)) : closed (eligible s) k=true := by
  simp only [closed,List.all_eq_true,Std.HashSet.mem_toList,Bool.and_eq_true,mem_eligible,
    decide_eq_true_eq,Std.HashSet.contains_iff_mem]
  intro p hp
  have h := (m p).mp hp.1
  have w := (c.shape h).2
  refine ⟨by omega,fun v hv => ?_⟩
  have step := c.stable h ((all_next _ _).mpr ⟨v,hv,rfl⟩)
  exact ⟨(m _).mpr step.1, Nat.le_trans (Nat.add_le_add_right step.2 2) hp.2⟩

private theorem id₃ : Identifies s₃ b3 :=
  identify_next equations all_next all_plus c3 l3 (fuel:=440000)
    (by decide +kernel) (eligible_inputs id₂ c2)

theorem third_checked :
    closed thirdSources = true ∧ linked thirdSources s₃ = true ∧ closed s₃ 7 = true ∧
    (s₃.toList.all fun p => p.head? == some 0 && [7,9,11,13].contains p.length) = true ∧
    [7,9,11,13].map (countAt s₃) = [7,171,2002,252902] ∧
    (s₃.toList.filter fun p => p.length == 7).Perm sevenEndpoints := by
  refine ⟨eligible_closure id₂ c2 (.inr ⟨by decide,rfl⟩),linking (eligible_inputs id₂ c2) id₃ l3,
    closure id₃ c3 (.inl (by decide)),members id₃ c3,count_full id₃ c3,?_⟩
  exact (sevens id₃ c3).trans (by decide +kernel)

def s₄ := nextLayer (eligible s₃)

def newSevenRep : Word := [0,2,5,3,1,6,4]

/-- Each orbit has seven zero-initial representatives, and the two orbits are disjoint. -/
theorem fourth_orbit_sizes :
    (dihedralMembers target).length = 7 ∧ (dihedralMembers newSevenRep).length = 7 ∧
    (dihedralMembers target ++ dihedralMembers newSevenRep).Nodup := by decide

private theorem id₄ : Identifies s₄ b4 :=
  identify_next equations all_next all_plus c4 l4 (fuel:=440000)
    (by decide +kernel) (eligible_inputs id₃ c3)

theorem fourth_checked :
    closed (eligible s₃) 7 = true ∧ linked (eligible s₃) s₄ = true ∧ closed s₄ 7 = true ∧
    (s₄.toList.all fun p => p.head? == some 0 && [7,9,11,13].contains p.length) = true ∧
    [7,9,11,13].map (countAt s₄) = [14,1503,45375,388492] ∧
    (s₄.toList.filter fun p => p.length == 7).Perm
      (dihedralMembers target ++ dihedralMembers newSevenRep) := by
  refine ⟨eligible_closure id₃ c3 (.inl (by decide)),linking (eligible_inputs id₃ c3) id₄ l4,
    closure id₄ c4 (.inl (by decide)),members id₄ c4,count_full id₄ c4,?_⟩
  exact (sevens id₄ c4).trans (by decide +kernel)

/-- Exact agreement between the original hash sets and the independently
checked tables, including every record of all five layers. -/
theorem replay :
    s₀.toList.Perm b0.words ∧ s₁.toList.Perm b1.words ∧ s₂.toList.Perm b2.words ∧
    s₃.toList.Perm b3.words ∧ s₄.toList.Perm b4.words :=
  ⟨id₀.perm c0,id₁.perm c1,id₂.perm c2,id₃.perm c3,id₄.perm c4⟩

theorem record_count :
    s₀.size + s₁.size + s₂.size + s₃.size + s₄.size = 934491 := by
  simp only [←Std.HashSet.length_toList,replay.1.length_eq,replay.2.1.length_eq,
    replay.2.2.1.length_eq,replay.2.2.2.1.length_eq,replay.2.2.2.2.length_eq,Book.len]
  decide +kernel

end HardPetal.FigureEight.Layers
