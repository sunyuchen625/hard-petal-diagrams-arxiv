import HardPetal.FigureEight
import Std.Data.HashSet.Lemmas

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

set_option maxHeartbeats 0 in
private theorem verified : (certificate && census) = true := by native_decide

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

set_option maxHeartbeats 0 in
theorem third_checked :
    closed thirdSources = true ∧ linked thirdSources s₃ = true ∧ closed s₃ 7 = true ∧
    (s₃.toList.all fun p => p.head? == some 0 && [7,9,11,13].contains p.length) = true ∧
    [7,9,11,13].map (countAt s₃) = [7,171,2002,252902] ∧
    (s₃.toList.filter fun p => p.length == 7).Perm sevenEndpoints := by native_decide

def s₄ := nextLayer (eligible s₃)

def newSevenRep : Word := [0,2,5,3,1,6,4]

/-- Each orbit has seven zero-initial representatives, and the two orbits are disjoint. -/
theorem fourth_orbit_sizes :
    (dihedralMembers target).length = 7 ∧ (dihedralMembers newSevenRep).length = 7 ∧
    (dihedralMembers target ++ dihedralMembers newSevenRep).Nodup := by decide

set_option maxHeartbeats 0 in
theorem fourth_checked :
    closed (eligible s₃) 7 = true ∧ linked (eligible s₃) s₄ = true ∧ closed s₄ 7 = true ∧
    (s₄.toList.all fun p => p.head? == some 0 && [7,9,11,13].contains p.length) = true ∧
    [7,9,11,13].map (countAt s₄) = [14,1503,45375,388492] ∧
    (s₄.toList.filter fun p => p.length == 7).Perm
      (dihedralMembers target ++ dihedralMembers newSevenRep) := by native_decide

end HardPetal.FigureEight.Layers
