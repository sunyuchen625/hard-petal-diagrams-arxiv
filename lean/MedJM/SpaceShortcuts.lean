import SpaceEnvelope

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}

open Shield Fixed

/-- The fixed-cut path and its contraction have the same endpoints. -/
theorem contract14 (h : Least u) (l : u.length+8≤N) (o : N%2=1) :
    ∃ w, Witness w u N 2 ∧ Peak w u.length 2 ∧ OneRun (N+2) w u ∧
      (∃ a b, CyclicEq w a ∧ Triple a b ∧ Downhill b u) ∧ Once N w u := by
  obtain ⟨w,_,v,e,_,lb,op,_⟩ := theorem14_fixed h.1 (minimal_iff.mp h.local).minimum.safe l o
  have t := from_opening op
  rw [e] at t
  have a := threshold (by omega) v e lb t.projections.1
  have m := actual (Board.witness a) (by omega)
  obtain ⟨p,q,r,x,y,z,d⟩ := op.contract
  exact ⟨w,m,from_witness h m,t,⟨p,q,x,y,(down_X z).trans (down_tail d)⟩,by rw [←e]; exact op.once⟩

/-- For one and the same witness even when u is not minimal.
For a lower bound we allow any number of the enlarged moves. -/
theorem contract15 (h : IsPetalWord u) (l : 5*u.length+4≤N) (o : N%2=1) :
    ∃ w, Witness w u N 4 ∧ Omega.Rigid w ∧
      (∀ B, reaches w B ↔ N+4≤B ∧ reaches u B) ∧
      (∀ B, Once B w u ↔ N+2≤B) ∧
      (∀ B, Enlarged B w u ↔ N+2≤B) ∧
      (∀ B, (∃ q : Word, q.length<N ∧ Enlarged B w q) ↔ N+2≤B) ∧
      (Least u → Peak w u.length 4) := by
  obtain ⟨w,v,j,s,_,r,d,p,b,m,_⟩ := composite15 h l o
  have t := threshold s v j d p
  have a := actual (Board.witness t) (by omega)
  exact ⟨w,a,r,through_word t s,
    fun B => ⟨fun y => b _ _ s y.enlarged,m.mono⟩,
    fun B => ⟨fun y => b _ _ s y,fun y => (m.mono y).enlarged⟩,
    fun B => ⟨fun ⟨q,k,x⟩ => b _ _ k x,fun y => ⟨u,s,(m.mono y).enlarged⟩⟩,
    fun g => from_witness g a⟩

end
end HardPetal.Space
