import TrailIterate

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Chords Block Omega Space Petal

/-- A single path to the given word, cut exactly at the first decrease.
Both path segments are ordinary. The cap and the two insertions are
attained on the initial segment, before proceeding to the given target. -/
structure FourAt (p w : Word) (N : ℕ) : Prop where
  valid : IsPetalWord w
  size : w.length=N
  rigid : Rigid w
  clear : 1∉tests w
  knot : Spherical (curve w) (curve p)
  lower : ∀ q, ∀ t : Path w q, q.length<N → N+4≤t.peak ∧ 2≤t.inserts
  attains : ∃ q, ∃ s : Path w q, ∃ z : Path q p, s.first ∧
    (s.join z).ordinary ∧ s.peak=N+4 ∧ s.inserts=2 ∧ (s.join z).peak=N+4
  value : Least p → Values w N 4

theorem covered (g : IsPetalWord p) (b : below p v) (c : covers p v)
    (pos : 0<v.length) (hn : p.length+8*v.length≤N) (o : N%2=1) :
    ∃ w, FourAt p w N := by
  obtain ⟨w,h,l,d,a⟩ := peel_cover g c b pos hn o
  have clear := cleared d
  have i := a.plain
  have e := Space.path h i.bounded
  have low (q : Word) (s : Path w q) (f : q.length<N) :
      N+4≤s.peak ∧ 2≤s.inserts := by
    have y := Chords.first_peak h (by omega) clear (by omega : q.length<w.length) s.bounded
    have := s.ceiling
    omega
  refine ⟨w,h,l,Shield.rigid h clear,clear,e,low,?_,?_⟩
  · obtain ⟨r,x,t,u,f,j,k⟩ := a
    obtain ⟨q,s,z,rfl,m⟩ := t.split_first x
    obtain ⟨z',y,zp⟩ := ordinary_iff.mp k
    have ⟨hi,lo⟩ := low q s (by rw [←l];exact m.1)
    rw [Path.join_inserts] at j
    rw [Path.join_peak] at f
    obtain ⟨hs,hz⟩ := (s.join_ordinary z).mp u
    refine ⟨_,s,z.join z',m,(s.join_ordinary _).mpr
      ⟨hs,(z.join_ordinary _).mpr ⟨hz,y⟩⟩,by omega,by omega,?_⟩
    rw [Path.join_peak,Path.join_peak]
    omega
  intro k
  have cost : HasExcess p.length w 4 := by
    intro B
    constructor
    · rintro ⟨q,f,v⟩
      obtain ⟨s,y⟩ := bounded_iff.mp v
      have := (low q s (by omega)).1
      omega
    intro f
    exact ⟨_,rfl,i.bounded.mono f⟩
  exact values_of_size (from_size h k e rfl cost) l

theorem first_four (g : IsPetalWord p) (hn : 5*p.length+4≤N) (o : N%2=1) :
    ∃ w, FourAt p w N := by
  have odd := g.1
  have l := alt_size p
  exact covered g (fun _ m => g.mem_lt (alt_mem m))
    (alt_cover p) (by omega) (by omega) o
end HardPetal.Trail
