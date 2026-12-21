import ExchangeIndices

namespace HardPetal.Exchange
open Omega
variable {p q : Word} {N b j r u v m w t : ℕ}

/-- The two exchanged edges have distinct initial indices. Their index
order may be the reverse of the order of the height blocks. -/
theorem ordered (o : N%2=1) (h : b<N) (a : u<v) (d : v<N)
    (x : Paired N b u) (y : Paired N b v) : DisjointEdges N u v := by
  unfold Paired at x y
  unfold DisjointEdges
  split at x <;> split at y <;> omega

structure Witness (p q : Word) (r b u v m w : ℕ) : Prop where
  disjoint : DisjointEdges p.length u v
  start : Paired p.length b u
  stop : Paired p.length b v
  gap : m+2 ≤ w
  last : w+1 < p.length
  height : Distinguished p.length r m w (edge p u) (edge p v)
  other : ∀ e ∈ pairsAtZero (orbitWord p r b false), validOtherPair m w e.1 e.2 = true
  result : q = (orbitWord p r b false).map (swapMW m w)

theorem iff_witness (g : IsPetalWord p) (l : b<p.length) :
    XMoveAtZero (orbitWord p r b false) q ↔
      ∃ u v m w, Witness p q r b u v m w := by
  rw [XMoveAtZero,orbitWord_length]
  constructor
  · rintro ⟨_,_,m,w,a,h,⟨x,xm,xh⟩,⟨y,ym,yh⟩,j,e⟩
    obtain ⟨u,s,d,rfl⟩ := (pairs g l r x).mp xm
    obtain ⟨v,t,f,rfl⟩ := (pairs g l r y).mp ym
    rcases lt_trichotomy u v with k|rfl|k
    · exact ⟨u,v,m,w,ordered g.1 l k t d f,d,f,a,h,.inl ⟨xh,yh⟩,j,e⟩
    · simp only [samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at xh yh
      omega
    exact ⟨v,u,m,w,ordered g.1 l k s f d,f,d,a,h,.inr ⟨xh,yh⟩,j,e⟩
  rintro ⟨u,v,m,w,z⟩
  obtain ⟨⟨u1,u2,u3⟩,x,y,s,t,a,d,e⟩ := z
  have i := (pairs g l r (rotated p r u)).mpr ⟨u,by omega,x,rfl⟩
  have j := (pairs g l r (rotated p r v)).mpr ⟨v,u2,y,rfl⟩
  refine ⟨g.1,by have := g.1;omega,m,w,s,t,?_,?_,d,e⟩
  · exact a.elim (fun h => ⟨_,i,h.1⟩) (fun h => ⟨_,j,h.1⟩)
  exact a.elim (fun h => ⟨_,j,h.2⟩) (fun h => ⟨_,i,h.2⟩)

end HardPetal.Exchange
