import TrailTargets
import RigidTransfer
import GapReturn

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Chords Block Omega Space Petal

/-- Removing the four distinguished vertices leaves two complementary
arc lengths, exactly one even. The shorter formula includes empty arcs. -/
theorem parity {u v : ℕ} (o : N%2=1) (d : DisjointEdges N u v) :
    let a := v-u-2
    let b := N-2-(v-u)
    a+b+4=N ∧ (a%2=0 ↔ u%2=v%2) ∧ (b%2=0 ↔ u%2≠v%2) := by
  unfold DisjointEdges at d
  dsimp
  omega

theorem lemma23 (g : IsPetalWord p) (l : 5≤p.length) :
    ((∃ r u v z, InDihedralOrbit p r ∧ TPlusStep r u ∧
        InDihedralOrbit u v ∧ XMoveAtZero v z) ↔ ∃ q, CyclicEq p q ∧ isolated q) ∧
    ((∃ q, CyclicEq p q ∧ isolated q) →
        ∃ u v z, TPlusStep p u ∧ CyclicEq u v ∧ XMoveAtZero v z) := by
  obtain ⟨a,b,_⟩ := isolated_criterion g l
  exact ⟨(closure_iff_orbit g).symm.trans a,b.mp⟩

/-- Lemma 4.2 with a minimum over the whole spherical class and
an unrestricted quantifier over paths from the substitution. -/
theorem lemma42 {z : ℕ} (pval : IsPetalWord p) (a : 1<p.length)
    (qval : IsPetalWord q) (g : Rigid q) (b : 5≤q.length) (l : z<q.length) :
    let w := inflate z p q
    w.length=p.length+q.length-1 ∧
    (Least p → IsPetalWord w ∧ ∀ v, ∀ t : Path w v, v.length<w.length → 1≤t.inserts) ∧
    (Rigid p → IsPetalWord w ∧ Rigid w) := by
  refine ⟨Block.size qval l p,?_,fun h => Fixed.rigid_replacement pval h a qval g b l⟩
  intro m
  have h : Safe p := (minimal_iff.mp m.local).minimum.safe
  obtain ⟨s,c⟩ := at_height pval a h qval b g l
  refine ⟨s,fun v t e => ?_⟩
  by_contra! r
  exact (not_le_of_gt e) (c _ (.refl _) v (t.bounded.mono (t.ceiling.trans (by omega))))

end HardPetal.Trail
