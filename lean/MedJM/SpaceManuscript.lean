import SpaceFirst

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}


open Shield

/-- A witness at the prescribed word u, with an ordinary upper
path and a lower bound over the full move system. -/
structure Diagram (A : Set V) (w u : Word) (N e : ℕ) : Prop where
  valid : IsPetalWord w
  size : w.length=N
  knot : Spherical A (curve w)
  picture : Projection (w.length/2) (Board.heights w) w
  upper : Plain (N+e) w u
  first : ∀ B, (∃ x : Word, x.length<N ∧ ReachableBounded B w x) ↔ N+e≤B
  target : ∀ B, ReachableBounded B w u ↔ N+e≤B

theorem diagram (a : IsCompact A) (s : Spherical A (curve u)) (g : Witness w u N e) :
    Diagram A w u N e :=
  ⟨g.cost.valid,g.cost.size,s.trans (Spherical.symm (sound g.cost.type))
    a (compact _) (compact _),g.geometric,(g.cost.ordinary _).mpr le_rfl,
    g.cost.first,g.cost.target⟩

/-- Literal least peak and excess, with the endpoint allowed to
vary over all minimum petal words of the knot. -/
def Values (w : Word) (N e : ℕ) :=
  ∃ r : ReducibleToMinimum w, leastPeak w r=N+e ∧ excess w r=e

theorem values_of_size (t : Peak w n e) (g : w.length=N) : Values w N e :=
  ⟨t.reduce,t.values.2.1.trans (congrArg (·+e) g),t.values.2.2⟩

/-- Any specified minimum word is allowed. The input is a knot
in the chart and a diagram for it, with no path hypothesis. -/
theorem prescribed (a : Presented A) (g : IsPetalWord u) (s : Spherical A (curve u))
    (h : u.length=petalNumber A a) (l : petalNumber A a+8≤N) (o : N%2=1) :
    ∃ w, Diagram A w u N 2 ∧ OneRun (N+2) w u ∧ Values w N 2 := by
  obtain ⟨w,x,_,p,m,_⟩ := theorem14 ((minimal_length a g s).mpr h) (h.symm ▸ l) o
  exact ⟨_,diagram a.1 s x,p,values_of_size m x.cost.size⟩

/-- Prescribed endpoint, with no minimality premise. -/
theorem arbitrary (a : IsCompact A) (g : IsPetalWord u) (s : Spherical A (curve u))
    (l : 5*u.length+4≤N) (o : N%2=1) :
    ∃ w, Diagram A w u N 4 ∧ Omega.Rigid w ∧
      (∀ B k q, q.length<N → ReachableWithInsertions B k w q → 2≤k) ∧
      (Least u → Values w N 4) := by
  obtain ⟨w,x,_,r,k,t⟩ := theorem15 g l o
  exact ⟨_,diagram a s x,r,k,fun m => values_of_size (t m) x.cost.size⟩

theorem all_sizes (a : Presented A) (h : 5*petalNumber A a+4≤N) (o : N%2=1) :
    ∃ u w v, Least u ∧ Spherical A (curve u) ∧ u.length=petalNumber A a ∧ w≠v ∧
      Diagram A w u N 2 ∧ OneRun (N+2) w u ∧ Values w N 2 ∧
      Diagram A v u N 4 ∧ Omega.Rigid v ∧ Values v N 4 := by
  obtain ⟨u,g,s,l⟩ := (minimum a).2
  rw [←l] at h
  obtain ⟨w,v,d,m,_,r,k,t,_,j,b⟩ := both_costs g h o
  exact ⟨u,w,v,g,s,l,d,diagram a.1 s m,r,values_of_size k m.cost.size,
    diagram a.1 s t,j,values_of_size b t.cost.size⟩

theorem unknot (o : N%2=1) :
    (∃ w, IsPetalWord w ∧ w.length=N ∧ Spherical (curve [0]) (curve w) ∧
      ∃ r : ReducibleToMinimum w, 0<excess w r) ↔ 9≤N := by
  constructor
  · rintro ⟨w,h,k,t,r,e⟩
    have z := ((blocked_iff r).mpr e).2
    rw [k] at z
    exact (theorem13 o).mp ⟨w,h,k,t.symm,z⟩
  intro g
  obtain ⟨_,l,z,t,_⟩ := omega g o
  exact ⟨_,t.1,l,Spherical.symm z,t.reduce,by rw [t.values.2.2];decide⟩

theorem offset {j : ℕ} (h : j<8) (l : j%2=0) :
    ¬∀ (A : Set V) (a : Presented A), ∃ w, IsPetalWord w ∧
      w.length=petalNumber A a+j ∧ Spherical A (curve w) ∧
      ∃ r : ReducibleToMinimum w, 0<excess w r := by
  intro g
  let a := presented one.1
  have e : petalNumber _ a=1 := ((minimal_length a one.1 (related.refl _)).mp one).symm
  have k := (unknot (N:=petalNumber _ a+j) (by omega)).mp (g _ a)
  omega

#print axioms prescribed
#print axioms arbitrary
#print axioms all_sizes
#print axioms unknot

end
end HardPetal.Space
