import TrailSharp

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Space Petal
variable {w : Word}

/-- Theorem 1.4. The height cut stays fixed along this very path.
The lower bound allows both additional symmetries. -/
theorem prescribed (g : IsPetalWord p)
    (m : ∀ q, IsPetalWord q → Spherical (curve p) (curve q) → p.length≤q.length)
    (l : p.length+8≤N) (o : N%2=1) :
    ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ Spherical (curve w) (curve p) ∧
      (∃ t : Path w p, t.ordinary ∧ t.peak=N+2 ∧ t.inserts=1) ∧
      (∀ q, ∀ s : Path w q, q.length<N → N+2≤s.peak ∧ 1≤s.inserts) ∧
      ∃ r : ReducibleToMinimum w, leastPeak w r=N+2 ∧ excess w r=2 := by
  obtain ⟨w,a,b,d,t,_⟩ := Space.theorem14 ⟨g,m⟩ l o
  refine ⟨w,t.1,a.cost.size,b,one_path d,?_,values_of_size t a.cost.size⟩
  intro q s e
  have z := (a.cost.first _).mp ⟨_,e,s.bounded⟩
  have := s.ceiling
  have := a.cost.size
  omega

/-- Theorem 1.5. The target need not be minimal. -/
theorem arbitrary (g : IsPetalWord p) (l : 5*p.length+4≤N) (o : N%2=1) :
    ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ Omega.Rigid w ∧
      Spherical (curve w) (curve p) ∧
      (∃ t : Path w p, t.ordinary ∧ t.peak=N+4) ∧
      (∀ q, ∀ s : Path w q, q.length<N → N+4≤s.peak ∧ 2≤s.inserts) ∧
      (Least p → ∃ r : ReducibleToMinimum w, leastPeak w r=N+4 ∧ excess w r=4) := by
  obtain ⟨w,a,b,d,z,u⟩ := Space.theorem15 g l o
  obtain ⟨s,j,f⟩ := ordinary_iff.mp ((a.cost.ordinary _).mpr le_rfl)
  refine ⟨_,a.cost.valid,a.cost.size,d,b,⟨s,j,le_antisymm f
    ((a.cost.target _).mp s.bounded)⟩,?_,fun h => values_of_size (u h) a.cost.size⟩
  exact fun q t e => ⟨(a.cost.first _).mp ⟨q,e,t.bounded⟩,z _ _ _ e (t.counted le_rfl)⟩

/-- The minimum is attained by an actual first decrease. This holds
whether the initially supplied path went directly to a minimum or
continued for a while after reaching a shorter word. -/
theorem first_peak (h : ∀ B, (∃ q, ReachableBounded B p q ∧ q.length<p.length) ↔ N≤B) :
    IsLeast {i : ℕ | ∃ q, ∃ t : Path p q, t.first ∧ t.peak=i} N := by
  obtain ⟨q,x,m⟩ := (h _).mpr le_rfl
  obtain ⟨t,u⟩ := bounded_iff.mp x
  obtain ⟨r,z,f,b,_⟩ := stop_early t m
  have k {w : Word} (s : Path p w) (v : s.first) : N≤s.peak :=
    (h _).mp ⟨_,s.bounded,v.1⟩
  refine ⟨⟨_,z,f,le_antisymm (b.trans u) (k z f)⟩,?_⟩
  rintro i ⟨_,s,j,rfl⟩
  exact k s j

end HardPetal.Trail
