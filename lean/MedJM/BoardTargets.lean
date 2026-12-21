import BoardMinimum

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open MedJM Omega
variable {p w : Word} {N n e : ℕ}

theorem theorem14_grid (u : Least p) (b : p.length+8 ≤ N) (o : N%2=1) :
    ∃ w, Witness w p N 2 ∧ OneRun (N+2) w p ∧ Excess w p.length 2 ∧
      (Rigid p → Rigid w) := by
  obtain ⟨w,t,r,_,k⟩ := theorem14 u.minimum b o
  exact ⟨w,witness t,r,(witness t).excess u,k⟩

theorem theorem15_grid (v : IsPetalWord p) (b : 5*p.length+4 ≤ N) (o : N%2=1) :
    ∃ w, Witness w p N 4 ∧ Rigid w ∧
      (∀ B k q, q.length<N → ReachableWithInsertions B k w q → 2≤k) := by
  obtain ⟨w,t,r,k⟩ := MedJM.theorem15 v b o
  exact ⟨w,witness t,r,k⟩

def Pair (p : Word) (N : ℕ) :=
  ∃ x y, x≠y ∧ Witness x p N 2 ∧ OneRun (N+2) x p ∧ Excess x p.length 2 ∧
    Witness y p N 4 ∧ Rigid y ∧ Excess y p.length 4

theorem both_grid (u : Least p) (b : 5*p.length+4 ≤ N) (o : N%2=1) : Pair p N := by
  obtain ⟨x,y,d,t,r,_,s,k,_⟩ := both_minimum u.minimum b o
  exact ⟨x,y,d,witness t,r,(witness t).excess u,witness s,k,(witness s).excess u⟩

/-- No completeness assumption on the move graph is used here. -/
theorem all_represented (A : Set V) (h : ∃ p, IsPetalWord p ∧ Iso A (diagram p)) :
    ∃ p, Least p ∧ Iso A (diagram p) ∧
      ∀ N, 5*p.length+4 ≤ N → N%2=1 → Pair p N := by
  obtain ⟨p,u,t⟩ := exists_least A h
  exact ⟨p,u,t,fun _ => both_grid u⟩

theorem both_trivial (b : 9≤N) (o : N%2=1) : Pair [0] N := both_grid least_one b o

theorem omega_grid (b : 9≤N) (o : N%2=1) :
    Rigid (Omega.word N) ∧ (Omega.word N).length=N ∧
    Iso (diagram (Omega.word N)) (diagram [0]) ∧ Excess (Omega.word N) 1 2 ∧
    ReachableWithInsertions (N+2) 1 (Omega.word N) [0] ∧
    (∀ B k, ReachableWithInsertions B k (Omega.word N) [0] → 1≤k) := by
  obtain ⟨_,l,t,g,h,r,m⟩ := theorem13_host b o
  exact ⟨g,l,sound t,to_excess (Exact.of_min t least_one.minimum h) least_one rfl (sound t),r,m⟩

/-- The one extra implication needed for the converse of Theorem 1.3,
restricted to words of at most seven petals. -/
theorem theorem13_grid
    (small : ∀ p : Word, IsPetalWord p → p.length≤7 →
      Iso (diagram p) (diagram [0]) → Same p [0]) (o : N%2=1) :
    (∃ w : Word, IsPetalWord w ∧ w.length=N ∧ Iso (diagram w) (diagram [0]) ∧
      ¬∃ q, Least q ∧ ReachableBounded N w q) ↔ 9≤N := by
  constructor
  · rintro ⟨w,h,l,u,t⟩
    by_contra! j
    exact t ⟨[0],least_one,(smallUnknots _ h (small _ h (by omega) u) (by omega)).bounded l.le⟩
  · intro b
    obtain ⟨_,l,a,x,_⟩ := omega_grid b o
    exact ⟨_,x.1,l,a,fun g => by have := (x.2.2.2 _).mp g;omega⟩

/-- For any computed exact excess the only missing direction is
reachability of *some* true minimum, at an unspecified cap. -/
theorem transfer_exact (h : Exact w n e)
    (c : ∃ p, Least p ∧ Same w p) : Excess w n e := by
  obtain ⟨p,u,t⟩ := c
  exact to_excess h u ((h.minimal u.1 t).mp u.minimum) (sound t)

end
end HardPetal.Board
