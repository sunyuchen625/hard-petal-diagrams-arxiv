import OutsideRead

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

open Space Trail
variable {p q : Word} {N : ℕ}

theorem invariant (a : Diagram p K) (b : Diagram q D) (t : Path p q) :
    Iso K D ∧ Spherical K D := Star.invariant a.reads b.reads t

theorem same_word (a : Diagram p K) (b : Diagram p D) :
    Iso K D ∧ Spherical K D := Star.same_word a.reads b.reads

theorem same_knot (a : Diagram p K) (b : Diagram q D) :
    Spherical K D ↔ related p q := Star.same_knot a.reads b.reads

/-- Sizes of diagrams using the unbounded component definition. -/
def lengths (K : Set V) := {n : ℕ | ∃ q D, Diagram q D ∧ Spherical K D ∧ q.length=n}

theorem length_set (k : IsCompact K) : lengths K=Star.lengths K := by
  ext n
  constructor
  · rintro ⟨q,D,t,m,rfl⟩
    exact ⟨_,_,t.reads,m,rfl⟩
  rw [Star.length_set k]
  rintro ⟨q,t,m,rfl⟩
  exact ⟨_,_,canonical t,m,rfl⟩

theorem actual_minimum (k : Presented K) :
    IsLeast {n : ℕ | ∃ q D, Diagram q D ∧ Spherical K D ∧ q.length=n} (petalNumber K k) := by
  change IsLeast (lengths K) _
  rw [length_set k.1]
  exact Star.actual_minimum k

theorem Diagram.least (a : Diagram p K) :
    Space.Least p ↔ IsLeast (lengths K) p.length := by
  rw [length_set a.reads.presented.1]
  exact a.reads.least

def peaks (p : Word) (K : Set V) :=
  {i : ℕ | ∃ q D, Diagram q D ∧ Spherical K D ∧ IsLeast (lengths K) q.length ∧
    ∃ t : Path p q, t.peak=i}

theorem peak_set (a : Diagram p K) : peaks p K=Star.peaks p K := by
  ext i
  constructor
  · rintro ⟨q,D,t,m,g,l,rfl⟩
    rw [length_set a.reads.presented.1] at g
    exact ⟨_,_,t.reads,m,g,l,rfl⟩
  rw [a.reads.peaks]
  rintro ⟨q,g,t,rfl⟩
  have b := canonical g.1
  have j := (invariant a b t).2
  refine ⟨q,_,b,j,?_,t,rfl⟩
  rw [(minimal_length a.reads.presented g.1 j).mp g]
  exact actual_minimum _

theorem actual_peak (a : Diagram p K) (r : ReducibleToMinimum p) :
    IsLeast (peaks p K) (p.length+excess p r) := by
  rw [peak_set a]
  exact Star.actual_peak a.reads r

theorem spectrum (u : Diagram [0] U) (o : N%2=1) :
    (∃ w K, Diagram w K ∧ w.length=N ∧ Spherical U K ∧
      ∃ i, IsLeast (peaks w K) i ∧ N < i) ↔ 9≤N := by
  rw [←Space.unknot o]
  constructor
  · rintro ⟨w,K,a,e,k,h⟩
    refine ⟨w,a.reads.valid,e,(same_knot u a).mp k,a.reads.positive.mp ?_⟩
    rw [e,←peak_set a]
    exact h
  rintro ⟨w,v,e,k,h⟩
  have a := canonical v
  refine ⟨w,_,a,e,(same_knot u a).mpr k,?_⟩
  rw [←e,peak_set a]
  exact a.reads.positive.mpr h

end
end HardPetal.Petal.Fill.Outside
