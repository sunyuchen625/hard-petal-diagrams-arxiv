import SpaceUnknot

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal Omega
variable {w u v x y : Word} {N n e b : ℕ}

theorem from_witness (h : Least u) (f : Witness w u N e) : Peak w u.length e :=
  peak (f.exact h.local) (Lower.pass h.2 (sound f.cost.type))

theorem theorem14 (h : Least u) (b : u.length+8≤N) (o : N%2=1) :
    ∃ w, Witness w u N 2 ∧ related w u ∧ OneRun (N+2) w u ∧ Peak w u.length 2 ∧
      (Rigid u → Rigid w) := by
  obtain ⟨w,t,r,_,k⟩ := Petal.theorem14 h.local b o
  exact ⟨_,t,sound t.cost.type,r,from_witness h t,k⟩

theorem theorem15 (v : IsPetalWord u) (b : 5*u.length+4≤N) (o : N%2=1) :
    ∃ w, Witness w u N 4 ∧ related w u ∧ Rigid w ∧
      (∀ B k q, q.length<N → ReachableWithInsertions B k w q → 2≤k) ∧
      (Least u → Peak w u.length 4) := by
  obtain ⟨w,t,r,e⟩ := Petal.theorem15 v b o
  exact ⟨_,t,sound t.cost.type,r,e,fun h => from_witness h t⟩

def Pair (p : Word) (N : ℕ) :=
  ∃ x y, x≠y ∧ Witness x p N 2 ∧ related x p ∧ OneRun (N+2) x p ∧ Peak x p.length 2 ∧
    Witness y p N 4 ∧ related y p ∧ Rigid y ∧ Peak y p.length 4

theorem both_costs (h : Least u) (b : 5*u.length+4≤N) (o : N%2=1) : Pair u N := by
  obtain ⟨x,y,d,t,r,_,s,k,_⟩ := Petal.both h.local b o
  exact ⟨x,y,d,t,sound t.cost.type,r,from_witness h t,s,sound s.cost.type,k,from_witness h s⟩

theorem trivial (b : 9≤N) (o : N%2=1) : Pair [0] N := both_costs one b o

/-- A single representative suffices. All comparisons use full
joint PL ambient isotopy of the sphere, with no constraint at infinity. -/
theorem every (a : IsCompact A) (h : ∃ p, IsPetalWord p ∧ Spherical A (curve p)) :
    ∃ p, Least p ∧ Spherical A (curve p) ∧
      ∀ N, 5*p.length+4≤N → N%2=1 → Pair p N := by
  classical
  obtain ⟨w,v,g⟩ := h
  have j : ∃ n, ∃ p : Word, IsPetalWord p ∧ Spherical A (curve p) ∧ p.length=n :=
    ⟨_,w,v,g,rfl⟩
  obtain ⟨p,t,k,e⟩ := Nat.find_spec j
  have m : Least p := by
    refine ⟨t,?_⟩
    intro q y z
    rw [e]
    exact Nat.find_min' j ⟨q,y,k.trans z a (compact _) (compact _),rfl⟩
  exact ⟨p,m,k,fun _ => both_costs m⟩

#print axioms doubling
#print axioms figure_eight
#print axioms three_required
#print axioms theorem13
#print axioms theorem14
#print axioms theorem15
#print axioms every

end
end HardPetal.Space
