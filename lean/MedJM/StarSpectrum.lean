import StarMinimum
import TrailConnection

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

open Space Trail
variable {p q : Word} {N : ℕ}

theorem Reads.moves (a : Reads p K) (b : Reads q D) (c : Connection) :
    Spherical K D ↔ Nonempty (Path p q) :=
  (same_knot a b).trans (c.moves a.valid b.valid)

theorem Reads.reduces (a : Reads p K) (h : i∈Star.peaks p K) :
    ReducibleToMinimum p := by
  rw [a.peaks] at h
  obtain ⟨q,g,t,rfl⟩ := h
  exact ⟨t.peak,q,g,t.bounded⟩

theorem Reads.positive (a : Reads p K) :
    (∃ i, IsLeast (Star.peaks p K) i ∧ p.length < i) ↔
      ∃ r : ReducibleToMinimum p, 0<excess p r := by
  constructor
  · rintro ⟨i,h,k⟩
    have r := a.reduces h.1
    rw [h.unique (actual_peak a r)] at k
    exact ⟨r,by omega⟩
  rintro ⟨r,e⟩
  exact ⟨_,actual_peak a r,by omega⟩

/-- Both diagrams are arbitrary, including the planar reference
loop. The minimum ranges over drawings in the same spherical class. -/
theorem spectrum (u : Reads [0] U) (o : N%2=1) :
    (∃ w K, Reads w K ∧ w.length=N ∧ Spherical U K ∧
      ∃ i, IsLeast (Star.peaks w K) i ∧ N < i) ↔ 9≤N := by
  rw [←Space.unknot o]
  constructor
  · rintro ⟨w,K,a,e,k,h⟩
    refine ⟨w,a.valid,e,(same_knot u a).mp k,a.positive.mp ?_⟩
    rw [e]
    exact h
  rintro ⟨w,v,e,k,h⟩
  have a := canonical v
  refine ⟨w,_,a,e,(same_knot u a).mpr k,?_⟩
  rw [←e]
  exact a.positive.mpr h

theorem doubling (a : Reads (linearWord n) K) (g : 3≤n) :
    (∃ m∈lengths K, m<2*n+1) ∧
    (∀ i∈Star.peaks (linearWord n) K, 2*n+3 ≤ i) ∧
    (Connection → ∃ i, IsLeast (Star.peaks (linearWord n) K) i) := by
  obtain ⟨small,_,high⟩ := doubling_positive n g
  have f := actual_minimum (Space.presented a.valid)
  have j : lengths K = lengths (curve (linearWord n)) := by
    ext z
    constructor
    · rintro ⟨w,D,b,s,rfl⟩
      exact ⟨_,_,b,(same_knot (canonical a.valid) b).mpr ((same_knot a b).mp s),rfl⟩
    rintro ⟨w,D,b,s,rfl⟩
    exact ⟨_,_,b,(same_knot a b).mpr ((same_knot (canonical a.valid) b).mp s),rfl⟩
  refine ⟨by rw [j];exact ⟨_,f.1,small⟩,?_,fun c => ⟨_,actual_peak a (c.reduces a.valid)⟩⟩
  intro i h
  have r := a.reduces h
  have b := (actual_peak a r).2 h
  rw [linearWord_length] at b
  have := high r
  omega

end
end HardPetal.Petal.Fill.Star
