import FrequencyEscape
import FrequencyBands

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


variable {z : Events.Sample m}
open Events

theorem in_A (h : IsPetalWord w) (l : 5≤w.length) (g : Free w)
    (r : Recut w (Events.word z)) : A z := by
  apply (PetalumaBridge.gapFree_iff_noOrbitTMinus _).mpr
  intro u k v e
  exact g.undeletable h (by omega) (compose r
    ((recut_iff_orbit (r.petal h)).mpr k)) e

theorem pull (h : IsPetalWord w) (c : Recut w v) (k : 1∈tests v) : 1∈tests w :=
  (tests_iff h.1).mpr ((hasAtCut_one _).mp (recut_pull h c
    ((hasAtCut_one _).mpr ((tests_iff (c.petal h).1).mp k))))

theorem width {s : Batch m} (e : s.Correct) (h : i<s.data.size) :
    5≤s.data.data.length := by
  have y := (e.legal i h).2.1
  rw [Batch.input,row_len,Dinner.n] at y;omega

def apart (t : Table) :=
  subset (span t.size) (span t.size ^^^ chords (span t.size) t.data)
def canMove (t : Table) := subset (span t.size) (enabled (span t.size) t.data)

theorem countedA (t : Batch m) (v : t.check=true) (f : apart t.data=true) :
    t.amount≤count (m:=m) C := by
  have c := t.sound v
  apply t.contains c
  intro i h p r a
  have g := on_span.mpr h
  have u := (c.legal _ h).1
  have y := (chords_ok (P:=t.data.data) g u).mpr (pull u r a)
  exact (on_xor.mp (subset_spec f g)) (iff_of_true g y)

theorem countedB (t : Batch m) (v : t.check=true) (g : noGap t.data=true)
    (x : noExchange t.data=true) (w : exhibit t.data=true) :
    t.amount≤count (m:=m) (fun p => R p ∧ ¬C p) := by
  have c := t.sound v
  apply t.contains c
  intro i h p r
  have u := (c.legal _ h).1
  have y := width c h
  have z := no_switch u (by rwa [Batch.input,row_len]) (free_of g h (by omega))
    (mt (enabled_ok (on_span.mpr h) y).mpr (excludes x h))
  exact ⟨recut_rigid u z r,fun a => a (pull (r.petal u) (inverse u r) (exhibited w h u))⟩

theorem countedC (t : Batch m) (l : List Hint) (v : t.check=true) (g : noGap t.data=true)
    (x : canMove t.data=true) (a : routes t.data l=true) (f : l.all (link t.data)=true) :
    t.amount≤count (m:=m) (fun p => D p ∧ ¬R p) := by
  have c := t.sound v
  apply t.contains c
  intro i h p r
  have u := (c.legal _ h).1
  have y := width c h
  obtain ⟨_,w⟩ := (enabled_ok (on_span.mpr h) y).mp (subset_spec x (on_span.mpr h))
  exact ⟨(closed t c g a f h).step (reach_recut r le_rfl) r.length,fun k =>
    impossible u (recut_rigid (r.petal u) k (inverse u r)) w⟩

theorem countedD (t : Batch m) (h : Hint) (v : t.check=true) (g : noGap t.data=true)
    (x : request t.data h=true) (d : shorten t.data h=true) (f : link t.data h=true) :
    t.amount≤count (m:=m) (fun p => A p ∧ ¬D p) := by
  have c := t.sound v
  apply t.contains c
  intro i s p r
  have u := (c.legal _ s).1
  have y := width c s
  have j := inverse u r
  exact ⟨in_A u (by rwa [Batch.input,row_len]) (free_of g s (by omega)) r,
    fun k => escape t c x d f s (Safe.step k (reach_recut j le_rfl) j.length)⟩

end PetalProbability.Frequency
