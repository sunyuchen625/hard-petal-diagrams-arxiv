import FrequencyEnabled

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


def tableFlag (u : ℕ) (P : Matrix) :=
  someMask (fun j =>
    someMask (fun c =>
      someMask (fun a => if a+1<c ∧ (c+1<P.length ∨ 0<a) then
        mono u a (inc P.length c) (cut j P) &&& mono u (inc P.length a) c (cut j P)
        else 0) (List.range c)) (List.range P.length))
  (List.range P.length)

def noExchange (t : Table) :=
  subset (span t.size) (span t.size ^^^ tableFlag (span t.size) t.data)

theorem excludes (e : noExchange t=true) (h : i<t.size) :
    ¬on (enabled (span t.size) t.data) i := by
  intro x
  obtain ⟨p,b,v⟩ := (on_some ..).mp x
  obtain ⟨j,k,y⟩ := (on_some ..).mp v
  obtain ⟨a,c⟩ := p
  obtain ⟨r,s,d⟩ := in_pairs.mp b
  have o := on_span.mpr h
  apply (on_xor.mp (subset_spec e o))
  refine iff_of_true o ((on_some ..).mpr ⟨j,k,?_⟩)
  refine (on_some ..).mpr ⟨c,List.mem_range.mpr s,(on_some ..).mpr
    ⟨a,List.mem_range.mpr (by omega),?_⟩⟩
  rw [ite_eq_left (And.intro r d)]
  exact y

theorem segment_join {s : Batch m} (a k r : ℕ) (x : segment s a k=true)
    (y : segment s (a+k) r=true) : segment s a (k+r)=true := by
  unfold segment
  rw [←List.range'_append]
  simp only [Nat.one_mul,List.all_append,Bool.and_eq_true]
  exact ⟨x,y⟩

def exhibit (t : Table) := subset (span t.size)
  (one (span t.size) (swivel t.data t.rank 1))

theorem exhibited (e : exhibit t=true) (h : i<t.size) (a : IsPetalWord (row i t.data)) :
    1∈tests (row i t.data) := by
  have z : IsPetalWord (row i (swivel t.data t.rank 1)) := by
    rw [row_swivel];exact a.rotPos _
  rw [tests_iff a.1]
  have l := (one_ok (on_span.mpr h) z).mp (subset_spec e (on_span.mpr h))
  rw [row_swivel] at l
  exact ⟨_,⟨_,rfl⟩,l⟩

end PetalProbability.Frequency
