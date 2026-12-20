import HardPetal.Lanes.Action

namespace HardPetal.Lanes
open FigureEight

/-- An outgoing hint need only work when that move is legal. No premise
about a guessed move is used when checking that all moves have a hint. -/
def sent (t d : Table) (op : Op) (h : Hint) : Bool :=
  let u := span t.size
  subset h.use (route h.tr (span d.size)) &&
  subset h.use (eqRow u (norm u (after u t.data h op)) (move h.tr d.data))

variable {t d : Table} {op : Op} {h : Hint} {i : Nat}

theorem sent_spec (valid : t.sane=true) (test : sent t d op h=true)
    (hi : i<t.size) (active : on h.use i)
    (yes : can (row i t.data) (num i h.a) (num i h.b) (num i h.c) op) :
    fromZero (raw (row i t.data) (num i h.a) (num i h.b) (num i h.c)
      ((h.c.headD 0).testBit i) op) ∈ d.words := by
  obtain ⟨lookup,check⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨j,hj,cv⟩ := copy lookup active
  have hu := on_span.mpr hi
  have good := (Table.sane_spec valid hi).2
  have z := (on_eqRow hu _ _).mp (subset_spec check active)
  rw [row_move cv,row_norm hu,after_spec hu _ _ _ (by rwa [row_len]) yes] at z
  exact Table.mem.mpr ⟨j,hj,z.symm⟩

def back (t s : Table) (op : Op) (h : Hint) : Bool :=
  let u := span t.size
  let p := move h.tr s.data
  subset h.use (route h.tr (span s.size)) &&
  subset h.use (permits u p h op) &&
  subset h.use (eqRow u (norm u (after u p h op)) t.data) &&
  match op with
  | .insert => true
  | _ => subset h.use (less (s.rank.map (route h.tr)) t.rank)

/-- Insertion starts a layer. Every other predecessor must strictly
decrease the rank, including predecessors in a different length class. -/
def Pred (t : Table) (i : Nat) (s : Table) (op : Op) : Prop :=
  ∃ j, j<s.size ∧ match op with
    | .insert => Inserted (row j s.data) (row i t.data)
    | _ => num j s.rank < num i t.rank ∧ Follows (row j s.data) (row i t.data)

theorem back_spec {s : Table} (valid : s.sane=true) (test : back t s op h=true)
    (hi : i<t.size) (active : on h.use i) : Pred t i s op := by
  simp only [back,Bool.and_eq_true] at test
  obtain ⟨⟨⟨lookup,per⟩,check⟩,rank⟩ := test
  obtain ⟨j,hj,cv⟩ := copy lookup active
  have hu := on_span.mpr hi
  have good := (Table.sane_spec valid hj).2
  have yes := (permits_spec hu _ _ _).mp (subset_spec per active)
  have z := (on_eqRow hu _ _).mp (subset_spec check active)
  rw [row_norm hu,after_spec hu _ _ _ (by rw [row_move cv,row_len]; exact good) yes,
    row_move cv] at z
  rw [row_move cv] at yes
  refine ⟨j,hj,?_⟩
  rw [←z]
  have rel := raw_legal ((h.c.headD 0).testBit i) yes
  have drop (k : subset h.use (less (s.rank.map (route h.tr)) t.rank) = true) :
      num j s.rank < num i t.rank := by
    have hh := (on_less _ _).mp (subset_spec k active)
    rwa [read_route cv] at hh
  cases op <;> first | exact rel | exact ⟨drop rank,rel⟩

end HardPetal.Lanes
