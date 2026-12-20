import ShieldTheorem

/-! Count a single insertion, exchange and deletion as one move on
cyclic words. Cuts change only the starting point of the traversal.
For the lower bound we allow *every* step with the stated expansion. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {p q w t x y u v : Word} {z B C N : Nat}

def Triple (p q : Word) : Prop :=
  ∃ a b c d e, TPlusStep p a ∧ CyclicEq a b ∧ XMoveAtZero b c ∧
    CyclicEq c d ∧ TMinusAtHead d e ∧ CyclicEq e q

theorem Triple.expand (h : Triple p q) :
    q.length=p.length ∧ Plain (p.length+2) p q := by
  obtain ⟨a,b,c,d,e,g,i,j,k,l,r⟩ := h
  have ha : a.length=p.length+2 := by
    obtain ⟨u,v,r,hu,_,rfl⟩ := g
    exact tPlusAt_length p u v r hu
  have hb := cyclicEq_length i
  have hc := xMoveAtZero_length j
  have hd := cyclicEq_length k
  have he := tMinusAtHead_length l
  have hq := cyclicEq_length r
  refine ⟨by omega,.cons (by omega) (.insert g) ?_⟩
  refine .cons (by omega) (.cyclic i) (.cons (by omega) (.exchange j) ?_)
  exact .cons (by omega) (.cyclic k) (.cons (by omega) (.delete l) (cut r (by omega)))

/-- Exactly one triple, with ordinary petal moves before and after. -/
def Once (B : Nat) (p q : Word) : Prop :=
  ∃ a b, Plain B p a ∧ Triple a b ∧ Plain B b q

theorem Once.mono (g : Once B p q) (le : B≤C) : Once C p q := by
  obtain ⟨a,b,l,c,r⟩ := g
  exact ⟨a,b,l.mono le,c,r.mono le⟩

theorem Once.append (g : Once B p q) (d : Plain B q w) : Once B p w := by
  obtain ⟨a,b,l,c,r⟩ := g
  exact ⟨a,b,l,c,r.trans d⟩

theorem Plain.last (h : Plain B p q) : q.length≤B := by
  induction h with
  | refl _ e => exact e
  | cons _ _ _ ih => exact ih

theorem Once.expand (h : Once B p q) : Plain (B+2) p q := by
  obtain ⟨a,b,l,c,r⟩ := h
  exact (l.mono (by omega)).trans
    ((c.expand.2.mono (Nat.add_le_add_right l.last 2)).trans (r.mono (by omega)))

/-- All M paths interspersed with any number of moves admitting a local
expansion within two extra petals. The cap applies at the visible words. -/
inductive Enlarged (B : Nat) : Word → Word → Prop
  | ordinary {p q : Word} : ReachableBounded B p q → Enlarged B p q
  | extra {p a b q : Word} : ReachableBounded B p a →
      ReachableBounded (a.length+2) a b → Enlarged B b q → Enlarged B p q

theorem Once.enlarged (h : Once B p q) : Enlarged B p q := by
  obtain ⟨a,b,l,c,r⟩ := h
  exact .extra l.bounded c.expand.2.bounded (.ordinary r.bounded)

theorem Enlarged.expand (h : Enlarged B p q) : ReachableBounded (B+2) p q := by
  induction h with
  | ordinary e => exact e.mono (by omega)
  | @extra p a b q l c _ ih =>
    have bound : a.length≤B := by
      clear c ih
      induction l with
      | refl _ h => exact h
      | step _ _ _ _ _ _ i => exact i
    exact (l.mono (by omega)).trans ((c.mono (by omega)).trans ih)

theorem exchange_record {a m w : Nat} (fr : z∉t) (hz : z≤t.length)
    (ev : t.length%2=0) (h : next p (.X a m w) = some q) :
    ∃ u v, CyclicEq (surround z t p) u ∧ XMoveAtZero u v ∧ CyclicEq v (surround z t q) := by
  simp only [next] at h
  generalize p.take (p.idxOf a) = l at h
  generalize p.drop (p.idxOf a+1) = r at h
  split at h
  · rename_i e
    obtain rfl := Option.some.inj h.symm
    obtain ⟨rfl,le,re,ge,ok⟩ := e
    exact lift_exchange_trace fr hz ev le re ge ok
  · contradiction

theorem deletion_record {a : Nat} (fr : z∉t) (h : next p (.D a) = some q) :
    ∃ u v, CyclicEq (surround z t p) u ∧ TMinusAtHead u v ∧ CyclicEq v (surround z t q) := by
  simp only [next] at h
  generalize p.take (min (p.idxOf a) (p.idxOf (a+1))) = l at h
  generalize p.drop (min (p.idxOf a) (p.idxOf (a+1))+2) = r at h
  split at h
  · rename_i e
    obtain rfl := Option.some.inj h.symm
    rcases e with ⟨bound,ha,hb,rfl|rfl⟩
    · exact lift_minus_trace fr (.inl rfl) (by omega) ⟨ha,hb⟩
    · rw [show shrink a (a+1)=shrink (a+1) a by funext i; simp [shrink]]
      exact lift_minus_trace fr (.inr rfl) (by omega) ⟨hb,ha⟩
  · contradiction

theorem triple_record {j a m b d e : Nat} {rev : Bool}
    (fr : z∉t) (hz : z≤t.length) (ev : t.length%2=0)
    (i : next p (.I j m rev) = some u) (g : next u (.X a b d) = some v)
    (r : next v (.D e) = some q) : Triple (surround z t p) (surround z t q) := by
  obtain ⟨_,_,c1,ex,c2⟩ := exchange_record fr hz ev g
  obtain ⟨_,_,c3,del,c4⟩ := deletion_record fr r
  refine ⟨_,_,_,_,_,?_,c1,ex,cyclicEq_trans c2 c3,del,c4⟩
  rw [next] at i
  split at i
  · rename_i ok
    obtain rfl := Option.some.inj i.symm
    exact lift_plus fr hz ok.1 ok.2
  · contradiction

end HardPetal.Shield
#print axioms HardPetal.Shield.triple_record
#print axioms HardPetal.Shield.Enlarged.expand
