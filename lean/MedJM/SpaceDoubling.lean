import SpaceReflection

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}

open Omega
/-- The obstruction to a path at the original cap uses every
spherically minimal representative as a possible target. -/
def Blocked (w : Word) :=
  ¬Least w ∧ ¬∃ q, Least q ∧ ReachableBounded w.length w q

theorem obstructed (v : IsPetalWord w) (k : Hard w) : Blocked w := by
  have a := (hard_criterion v).mp k
  have m : ¬∃ q, Least q ∧ ReachableBounded w.length w q := by
    rintro ⟨q,b,t⟩
    exact a ⟨q,(minimal_iff.mp b.local).minimum,t⟩
  exact ⟨fun s => m ⟨_,s,.refl _ le_rfl⟩,m⟩

theorem torus (k : ℕ) (l : 1≤k) :
    Spherical (curve (linearWord (2*k))) (Torus.target (2*k+1) true) ∧
    Spherical (curve (linearWord (2*k+1))) (Torus.target (2*k+1) false) ∧
    related (compWord (linearWord (2*k))) (linearWord (2*k+1)) ∧
    related (compWord (linearWord (2*k+1))) (linearWord (2*k)) := by
  obtain ⟨a,b,_⟩ := Petal.torus l
  obtain ⟨u,v⟩ := mirrored_pair l
  exact ⟨realized (compact _) a,realized (compact _) b,related.ofIso u,related.ofIso v⟩

theorem theorem12 :
    (∀ n, 2≤n → Rigid (linearWord n)) ∧ Least (linearWord 2) ∧
    (∀ n, 3≤n → Blocked (linearWord n)) ∧
    (∀ k, 1≤k → Spherical (curve (linearWord (2*k))) (Torus.target (2*k+1) true) ∧
      Spherical (curve (linearWord (2*k+1))) (Torus.target (2*k+1) false)) ∧
    (∀ k, 2≤k → Descent (linearWord (2*k)) (4*k+1) (4*k+5) 7) ∧
    (∀ k, 1≤k → Descent (linearWord (2*k+1)) (4*k+3) (4*k+5) 4) ∧
    Peak (linearWord 3) 5 2 ∧ Peak (linearWord 4) 7 4 ∧ Peak (linearWord 5) 7 2 ∧
    Peak (linearWord 6) 9 4 ∧ Peak (linearWord 7) 9 2 :=
  ⟨theorem12_rigid,minimal_five,
    fun n l => obstructed (linearWord_isPetalWord n) (doubling_hard.2 n l),
    fun k l => ⟨(torus k l).1,(torus k l).2.1⟩,
    fun _ => theorem12_plus,fun _ => theorem12_minus,doubling⟩

#print axioms theorem12
#print axioms mirror_excess

end
end HardPetal.Space
