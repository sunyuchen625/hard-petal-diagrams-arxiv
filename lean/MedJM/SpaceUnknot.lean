import SpaceCosts

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}

open Omega AffineTest
theorem small (k : IsPetalWord w) (l : w.length≤7) (z : related w [0]) :
    ReachableNonincreasing w [0] := by
  rcases alternate k with h|⟨m,q,f,t,b,g,s⟩
  · exact h
  have x := (sound s).symm.trans z
  have h := f.width
  unfold Angular.N at h
  have a := simple
  simp only [Bool.and_eq_true] at a
  rcases diverse_short f (by omega) t b with y|y|y
  · exact (fails a.1.1.1 (by decide) ((x.invariant _).mp y)).elim
  · exact (fails a.1.1.2 (by decide) ((x.invariant _).mp y)).elim
  exact (fails a.1.2 (by decide) ((x.invariant _).mp y)).elim

theorem omega (b : 9≤N) (o : N%2=1) :
    Rigid (word N) ∧ (word N).length=N ∧ related (word N) [0] ∧ Peak (word N) 1 2 ∧
    ReachableWithInsertions (N+2) 1 (word N) [0] ∧
    (∀ B k, ReachableWithInsertions B k (word N) [0] → 1≤k) := by
  obtain ⟨g,u,x,t,l,d⟩ := Petal.omega b o
  exact ⟨g,u,related.ofIso x,peak t (lower_one _),l,d⟩

theorem theorem13 (o : N%2=1) :
    (∃ w : Word, IsPetalWord w ∧ w.length=N ∧ related w [0] ∧
      ¬∃ q, Least q ∧ ReachableBounded N w q) ↔ 9≤N := by
  constructor
  · rintro ⟨q,k,t,r,v⟩
    by_contra! l
    exact v ⟨[0],one,(small k (by omega) r).bounded t.le⟩
  intro b
  obtain ⟨_,t,z,s,_⟩ := omega b o
  exact ⟨_,s.1,t,z,fun g => by have := (s.2.2.2 _).mp g;omega⟩

end
end HardPetal.Space
