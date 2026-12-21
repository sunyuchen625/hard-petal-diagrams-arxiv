import FrequencyLinks

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


def noGap (t : Table) := subset (span t.size) (span t.size ^^^ gaps (span t.size) t.data)

theorem free_of {i} (h : noGap t=true) (a : i<t.size) (l : 0<t.data.length) :
    Free (row i t.data) := by
  have f := on_span.mpr a
  by_contra e
  exact (on_xor.mp (subset_spec h f)) (iff_of_true f ((gaps_iff f _ l).mpr e))

/-- Closure is required at every enabled pair of every represented
word. Between exchanges we allow an arbitrary chain of free moves. -/
structure Invariant (t : Table) : Prop where
  large : 5≤t.data.length
  legal : ∀ i<t.size, IsPetalWord (row i t.data)
  free : ∀ i<t.size, Free (row i t.data)
  closed : ∀ i<t.size, ∀ q, circleX (row i t.data) q → IsPetalWord q →
      ∃ j<t.size, Recut q (row j t.data)

theorem Invariant.stays (g : Invariant t) {B : ℕ} (path : ReachableBounded B p q)
    (s : i<t.size) (e : Recut (row i t.data) p) (l : B<p.length+2) :
    q.length=p.length := by
  induction path generalizing i with
  | refl => rfl
  | step u v w _ a path ih =>
    have r := g.legal _ s
    have z := e.petal r
    cases a with
    | cyclic h =>
      exact (ih s (e.cut h) (by rw [←cyclicEq_length h];exact l)).trans
        (cyclicEq_length h).symm
    | rot =>
      exact (ih s e.turn (by simpa)).trans (rotHeight_length _)
    | sym =>
      exact (ih s e.flip (by simpa)).trans (symWord_length _)
    | tPlus h =>
      obtain ⟨j,m,b,k,_,rfl⟩ := h
      have f := tPlusAt_length u j m b k
      have := path.head_le
      omega
    | tMinus h =>
      exact ((g.free _ s).undeletable r (by rw [row_len];have := g.large;omega) e h).elim
    | xMove h =>
      have d := StepM.preserves_isPetalWord z (.xMove h)
      have x := fromX z h
      obtain ⟨y,c,b⟩ := recut_transport z x (inverse r e)
      obtain ⟨j,u,f⟩ := g.closed _ s y b (c.petal d)
      exact (ih u (inverse d (compose c f)) (by rw [x.length];exact l)).trans x.length

theorem Invariant.safe (g : Invariant t) (s : i<t.size) : Safe (row i t.data) :=
  fun q p => (g.stays p s (.refl _) (by omega)).ge

theorem closed {l : List Hint} (b : Batch m) (c : b.Correct) (g : noGap b.data=true)
    (r : routes b.data l=true) (f : l.all (link b.data)=true)
    (s : i<b.data.size) : Safe (b.input i) := by
  have z : 5≤b.data.data.length := by
    have h := (c.legal i s).2.1
    rw [Batch.input,row_len,Dinner.n] at h
    omega
  have a : Invariant b.data :=
    ⟨z,fun i h => (c.legal i h).1,fun _ h => free_of g h (by omega),
      fun _ k _ => routing k r f⟩
  exact a.safe s

end PetalProbability.Frequency
