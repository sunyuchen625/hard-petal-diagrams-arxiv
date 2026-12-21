import ExchangeArc

namespace HardPetal.Exchange
open Omega
variable {p q : Word} {N b j r u v m w t : ℕ}

def Inside (m w x : ℕ) := m+2 ≤ x ∧ x < w
def Outside (m w x : ℕ) := x < m ∨ w+1 < x

theorem side (x y : ℕ)
    (z : x ≠ m ∧ x ≠ m+1 ∧ x ≠ w ∧ x ≠ w+1 ∧
         y ≠ m ∧ y ≠ m+1 ∧ y ≠ w ∧ y ≠ w+1 ∧
         (m+2 ≤ x ∧ x ≤ w-1 ↔ m+2 ≤ y ∧ y ≤ w-1)) :
    (Inside m w x ∧ Inside m w y) ∨ (Outside m w x ∧ Outside m w y) := by
  unfold Inside Outside
  omega

theorem avoids (o : N%2=1) (l : b<N) (a : t<N) (z : Paired N b t) :
    t≠b ∧ (t+1)%N≠b := by
  rw [wrap (by omega : t+1<N+N)]
  unfold Paired at z
  split at z <;> split <;> omega

theorem Witness.interval (g : IsPetalWord p) (s : r<p.length) (l : b<p.length)
    (z : Witness p q r b u v m w) (a : 2*j+1<size p.length u v) :
    let t := (Exchange.start p.length u v+2*j)%p.length
    let e := rotated p r t
    t ≠ b ∧ (t+1)%p.length ≠ b ∧
      e ∈ pairsAtZero (orbitWord p r b false) ∧
      ((Inside m w e.1 ∧ Inside m w e.2) ∨ (Outside m w e.1 ∧ Outside m w e.2)) := by
  have f := (arc_index z.disjoint).mpr ⟨j,a,rfl⟩
  obtain ⟨k,x⟩ := lemma21_evenArc g s l z.disjoint z.start z.stop
    z.gap z.last z.height z.other f
  obtain ⟨i,h⟩ := avoids g.1 l f.1 k
  exact ⟨i,h,(pairs g l r _).mpr ⟨_,f.1,k,rfl⟩, side _ _ x⟩

/-- Start with the actual exchange, retaining the word it produces.
The even list may be empty or wrap across zero. -/
theorem full (g : IsPetalWord p) (s : r<p.length) (l : b<p.length)
    (x : XMoveAtZero (orbitWord p r b false) q) :
    ∃ u v m w, Witness p q r b u v m w ∧
      (size p.length u v % 2 = 0 ∧ (p.length-4-size p.length u v)%2=1) ∧
      ∀ j, 2*j+1<size p.length u v →
        let t := (Exchange.start p.length u v+2*j)%p.length
        let e := rotated p r t
        t ≠ b ∧ (t+1)%p.length ≠ b ∧
          e ∈ pairsAtZero (orbitWord p r b false) ∧
          ((Inside m w e.1 ∧ Inside m w e.2) ∨ (Outside m w e.1 ∧ Outside m w e.2)) := by
  obtain ⟨u,v,m,w,h⟩ := (iff_witness g l).mp x
  have k := arc_size g.1 h.disjoint
  exact ⟨u,v,m,w,h,⟨k.1,k.2.2⟩,fun _ => h.interval g s l⟩

end HardPetal.Exchange
