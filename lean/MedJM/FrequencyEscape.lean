import FrequencyClosed

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


variable {h : Hint}

def request (t : Table) (h : Hint) :=
  let u := span t.size
  subset u (someMask (fun e => atKey u h e &&& available u t.data e) (pairs t.data.length))

def shorten (t : Table) (h : Hint) :=
  let u := span t.size
  subset u (h.use ||| gaps u (action u t.data h)) &&
    subset h.use (less (t.rank.map (route h.tr)) t.rank)

theorem request_ok (e : request t h=true) (l : 5≤t.data.length) (g : i<t.size) :
    circleX (row i t.data) (follow t h i) := by
  have a := on_span.mpr g
  obtain ⟨k,b,c⟩ := (on_some ..).mp (subset_spec e a)
  obtain ⟨p,d⟩ := on_and.mp c
  have m := (available_ok a (by omega : 0<t.data.length) _).mp d
  have v := perform (by simpa) (e:=k) (by rwa [row_len]) m
  rw [follow,(at_key a _ _).mp p]
  rwa [row_len] at v

theorem descend (l : 5≤t.data.length) (p : IsPetalWord (row i t.data)) (s : i<t.size)
    (r : request t h=true) (m : shorten t h=true) (f : link t h=true)
    (g : Safe (row i t.data)) :
    ∃ j<t.size, num j t.rank<num i t.rank ∧ Safe (row j t.data) := by
  obtain ⟨a,b⟩ := g.exchange p (request_ok r l s)
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp m
  have k := on_span.mpr s
  rcases on_or.mp (subset_spec d k) with u|u
  · obtain ⟨j,h,x,w⟩ := lookup s f u b
    have v := (on_less ..).mp (subset_spec e u)
    rw [w] at v
    exact ⟨j,h,v,a.step (reach_recut x le_rfl) x.length⟩
  have z : 0<(action (span t.size) t.data h).length := by
    rw [action,List.length_map];omega
  have o := (gaps_iff k _ z).mp u
  rw [action_ok k] at o
  exact (o (a.free b)).elim

/-- Ranks are arbitrary naturals. Only strict descent is needed.
Rank zero in the distributed hints corresponds to a single exchange. -/
theorem escape (x : Batch m) (c : x.Correct)
    (r : request x.data h=true) (m : shorten x.data h=true) (f : link x.data h=true)
    (s : i<x.data.size) : ¬Safe (x.input i) := by
  have z : 5≤x.data.data.length := by
    have h := (c.legal i s).2.1
    rw [Batch.input,row_len,Dinner.n] at h
    omega
  generalize d : num i x.data.rank=k
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    intro g
    obtain ⟨j,b,l,u⟩ := descend z (c.legal _ s).1 s r m f g
    exact ih _ (l.trans_eq d) b rfl u

end PetalProbability.Frequency
