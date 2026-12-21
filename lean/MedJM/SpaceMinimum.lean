import SpaceCommon

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}

theorem compact (w : Word) : IsCompact (curve w) := Board.compact_poly (poly_curve _)

def related (u v : Word) := Spherical (curve u) (curve v)

theorem related.refl (u : Word) : related u u := realized (compact _) (Petal.sound (.refl u))
theorem related.symm (h : related u v) : related v u := Spherical.symm h
theorem related.trans (h : related u v) (k : related v w) : related u w :=
  Spherical.trans h k (compact _) (compact _) (compact _)
theorem related.ofIso (h : Iso (curve u) (curve v)) : related u v := realized (compact _) h
theorem sound (h : Same u v) : related u v := related.ofIso (Petal.sound h)
theorem path (h : IsPetalWord u) (k : ReachableBounded b u v) : related u v :=
  sound (path_same h k)
theorem related.invariant (h : related u v) (D : Test G) :
    passes D (curve u) ↔ passes D (curve v) := by
  obtain ⟨_,a,m,n,t⟩ := h
  exact t.passes a (compact u).isClosed (compact v).isClosed m n D

def Lower (w : Word) (n : ℕ) := ∀ q : Word, IsPetalWord q → related w q → n≤q.length
def Least (p : Word) := IsPetalWord p ∧ Lower p p.length
def Peak (w : Word) (n e : ℕ) := IsPetalWord w ∧ Lower w n ∧
  (∃ q, Least q ∧ related w q ∧ q.length=n) ∧
  ∀ B, (∃ q, Least q ∧ ReachableBounded B w q) ↔ w.length+e≤B

theorem Least.local (k : Least w) : Minimal w :=
  ⟨k.1,fun _ g t => k.2 _ g (related.ofIso t)⟩

theorem Lower.pass (k : Lower w n) (s : related u w) : Lower u n :=
  fun q v g => k q v (s.symm.trans g)
theorem lower_one (u : Word) : Lower u 1 := fun _ v _ => v.2.1
theorem one : Least [0] := ⟨Board.least_one.1,lower_one _⟩

theorem peak (h : ExactPeak w n e) (a : Lower w n) : Peak w n e := by
  obtain ⟨g,_,⟨u,t,x,l⟩,c⟩ := h
  have s := related.ofIso x
  refine ⟨g,a,⟨u,⟨t.1,by rw [l];exact a.pass s.symm⟩,s,l⟩,fun B => ?_⟩
  rw [←c]
  constructor
  · rintro ⟨p,k,d⟩;exact ⟨p,k.local,d⟩
  rintro ⟨p,k,d⟩
  have j := (Petal.path g d).1
  have v : p.length=n := (le_antisymm (k.2 _ t.1 (j.symm.trans x))
    (t.2 _ k.1 (x.symm.trans j))).trans l
  exact ⟨p,⟨k.1,by rw [v];exact a.pass (path g d).symm⟩,d⟩

end
end HardPetal.Space
