import TrailMinimum

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Space Petal
variable {w : Word}

/-- Prepend ordinary nonincreasing moves, preserving the insertion count. -/
theorem prefix_down (d : Downhill p q) (g : p.length≤B)
    (a : ∃ t : Path q r, t.ordinary ∧ t.peak≤B ∧ t.inserts=k) :
    ∃ t : Path p r, t.ordinary ∧ t.peak≤B ∧ t.inserts=k := by
  induction d with
  | trans v _ i j => exact i g (j ((downhill_spec v).1.trans g) a)
  | cut c =>
    obtain ⟨t,o,h,l⟩ := a
    exact ⟨.step .cut c t,o,max_le g h,l⟩
  | drop d =>
    obtain ⟨t,o,h,l⟩ := a
    refine ⟨.step .drop ⟨_,_,cyclicEq_refl _,d,cyclicEq_refl _⟩ t,?_,max_le g h,?_⟩
    · simpa [Path.ordinary,Path.steps] using o
    simpa [Path.inserts,Path.steps] using l
  | exchange e =>
    obtain ⟨t,o,h,l⟩ := a
    refine ⟨.step .exchange e t,?_,max_le g h,?_⟩
    · simpa [Path.ordinary,Path.steps] using o
    simpa [Path.inserts,Path.steps] using l

theorem one_path (a : OneRun B p q) :
    ∃ t : Path p q, t.ordinary ∧ t.peak=B ∧ t.inserts=1 := by
  have h := a.projections.1.bounded.head_le
  obtain ⟨u,v,c,g,l,d⟩ := a
  have b := (downhill_spec d).1.trans l.le
  obtain ⟨t,o,f,m⟩ := prefix_down (k:=0) d l.le ⟨.stop q,by simp [Path.ordinary,Path.steps],b,rfl⟩
  have z := (le_antisymm f (l.ge.trans t.bounded.head_le))
  refine ⟨.step .cut c (.step .add g t),?_,?_,?_⟩
  · simpa [Path.ordinary,Path.steps] using o
  · simp only [Path.peak,z,←cyclicEq_length c,max_eq_right h]
  simpa [Path.inserts,Path.steps] using m

/-- Theorem 1.1 applied to the maximum on the given path. -/
theorem obstruction (v : IsPetalWord p) (c : Omega.Rigid p)
    (t : Path p q) (d : q.length<p.length) :
    p.length+2≤t.peak ∧ (5≤p.length → ¬AfterOne p → p.length+4≤t.peak) :=
  theorem11 v c d t.bounded

theorem omega (o : N%2=1) (a : 9≤N) :
    let w := Omega.word N
    IsPetalWord w ∧ w.length=N ∧ Omega.Rigid w ∧ Spherical (curve w) (curve [0]) ∧
    (∃ t : Path w [0], t.peak=N+2 ∧ t.inserts=1) ∧
    (∀ q, ∀ s : Path w q, q.length<N → N+2≤s.peak ∧ 1≤s.inserts) ∧
    ∃ r : ReducibleToMinimum w, leastPeak w r=N+2 ∧ excess w r=2 := by
  obtain ⟨g,l,z,t,i,_⟩ := Space.omega a o
  have b (q : Word) (s : Path (Omega.word N) q) (e : q.length<N) :
      N+2≤s.peak ∧ 1≤s.inserts := by
    have h := (obstruction t.1 g s (l.symm ▸ e)).1
    have := s.ceiling
    omega
  obtain ⟨s,x,y⟩ := counted_iff.mp i
  exact ⟨t.1,l,g,z,⟨s,le_antisymm x (b _ s (by simp;omega)).1,y⟩,b,values_of_size t l⟩

end HardPetal.Trail
