import StarDiagrams

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

open Space Trail
variable {p q w : Word} {N : ℕ}

/-- All sizes in a spherical class, allowing all drawings rather
than fixing the positions or slopes of the central rays. -/
def lengths (K : Set V) := {n : ℕ | ∃ q D, Reads q D ∧ Spherical K D ∧ q.length=n}

theorem length_set (k : IsCompact K) : lengths K=sizes K := by
  ext n
  constructor
  · rintro ⟨q,D,t,m,rfl⟩
    exact ⟨_,t.valid,m.trans t.spherical k t.presented.1 (compact _),rfl⟩
  rintro ⟨q,t,m,rfl⟩
  exact ⟨_,_,canonical t,m,rfl⟩

theorem actual_minimum (k : Presented K) :
    IsLeast {n : ℕ | ∃ q D, Reads q D ∧ Spherical K D ∧ q.length=n} (petalNumber K k) := by
  change IsLeast (lengths K) _
  rw [length_set k.1]
  exact (Space.minimum k).1

theorem Reads.least (a : Reads p K) :
    Space.Least p ↔ IsLeast (lengths K) p.length := by
  rw [minimal_length a.presented a.valid a.spherical]
  have h : IsLeast (lengths K) _ := actual_minimum a.presented
  exact ⟨fun k => k.symm ▸ h,fun g => g.unique h⟩

def peaks (p : Word) (K : Set V) :=
  {i : ℕ | ∃ q D, Reads q D ∧ Spherical K D ∧ IsLeast (lengths K) q.length ∧
    ∃ t : Path p q, t.peak=i}

theorem Reads.peaks (a : Reads p K) :
    Star.peaks p K={i : ℕ | ∃ q, Space.Least q ∧ ∃ t : Path p q, t.peak=i} := by
  ext i
  constructor
  · rintro ⟨q,D,b,s,h,t,k⟩
    have v := s.trans b.spherical a.presented.1 b.presented.1 (compact _)
    exact ⟨q,(minimal_length a.presented b.valid v).mpr
      (h.unique (actual_minimum a.presented)),t,k⟩
  rintro ⟨q,g,t,h⟩
  have m := (invariant a (canonical g.1) t).2
  refine ⟨q,_,canonical g.1,m,?_,t,h⟩
  rw [(minimal_length a.presented g.1 m).mp g]
  exact actual_minimum _

theorem actual_peak (a : Reads p K) (r : ReducibleToMinimum p) :
    IsLeast (peaks p K) (p.length+excess p r) := by
  rw [a.peaks,(peak_length r).2]
  exact Trail.minimum r

theorem prescribed (a : Reads p K) (m : IsLeast (lengths K) p.length)
    (l : p.length+8≤N) (o : N%2=1) :
    ∃ w, TwoAt p w N ∧ (∃ D, Reads w D) ∧
      (∀ D, Reads w D → Spherical K D ∧ IsLeast (peaks w D) (N+2)) ∧
      ∃ r : ReducibleToMinimum w, excess w r=2 ∧ leastPeak w r=N+2 := by
  have v := a.least.mpr m
  have f : Block.Safe p := (minimal_iff.mp v.local).minimum.safe
  obtain ⟨w,b⟩ := first_two a.valid f l o
  obtain ⟨r,j,e⟩ := b.value v
  refine ⟨w,b,⟨_,canonical b.valid⟩,fun D h => ⟨(same_knot a h).mpr b.knot.symm,?_⟩,r,e,j⟩
  rw [←j,←(peak_length r).2]
  exact actual_peak h r

theorem arbitrary (a : Reads p K) (l : 5*p.length+4≤N) (o : N%2=1) :
    ∃ w, FourAt p w N ∧ (∃ D, Reads w D) ∧
      (∀ D, Reads w D → Spherical K D) ∧
      (IsLeast (lengths K) p.length →
        (∀ D, Reads w D → IsLeast (peaks w D) (N+4)) ∧
        ∃ r : ReducibleToMinimum w, excess w r=4 ∧ leastPeak w r=N+4) := by
  obtain ⟨w,b⟩ := first_four a.valid l o
  refine ⟨w,b,⟨_,canonical b.valid⟩,fun _ h => (same_knot a h).mpr b.knot.symm,fun s => ?_⟩
  obtain ⟨r,j,e⟩ := b.value (a.least.mpr s)
  refine ⟨fun _ h => ?_,r,e,j⟩
  rw [←j,←(peak_length r).2]
  exact actual_peak h r


end
end HardPetal.Petal.Fill.Star
