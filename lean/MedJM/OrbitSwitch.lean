import Theorem51

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

open HardPetal.Block HardPetal.Chords

/-- Every presentation related to w by the allowed symmetries has
an exchange, and every such exchange lands in the class of v. -/
def switches (w v : Word) :=
  ∀ u, Recut w u → (∃ l, circleX u l) ∧ ∀ l, circleX u l → Recut v l

def involution (w : Word) := ∃ v, switches w v ∧ switches v w

theorem move_base {w u : Word} (a : Recut w u) (b : Recut u w)
    (t : involution w) : involution u := by
  obtain ⟨v,j,k⟩ := t
  refine ⟨v,fun _ r => j _ (compose a r),?_⟩
  intro s r
  exact ⟨(k s r).1,fun l h => compose b ((k s r).2 l h)⟩

theorem recut_rule {w v : Word} (e : IsPetalWord w) (g : Safe w) (a : circleX w v)
    (k : ∀ l, circleX w l → l=v) : switches w v := by
  intro u r
  obtain ⟨l,_,c⟩ := recut_transport e a r
  refine ⟨⟨_,c⟩,?_⟩
  intro y j
  obtain ⟨z,d,f⟩ := recut_transport (r.petal e) j (inverse e r)
  have b := (Safe.exchange (r.petal e) (g.step (reach_recut r le_rfl) r.length) j).2
  rw [←k z f]
  exact inverse b d

theorem single_switch (h : 20≤m) (a : stable p) (w : ¬exception p) (b : mark x p)
    (v : ∀ y, mark y p → y=x) (t : ¬triple x p) :
    switches (word p) (word (A x p)) := by
  refine recut_rule (Flow.valid p) a (Flow.actual h b) ?_
  intro l e
  obtain ⟨q,⟨y,d⟩,rfl⟩ := Flow.classify e (clear_of a) (fun k => w (.inl k))
  have z := v y (d.elim And.left (fun r => r.1.1))
  subst y
  rcases d with ⟨_,rfl⟩|⟨g,_⟩
  · rfl
  exact (t g).elim


def crowded (p : P m) := ∃ x y, x≠y ∧ mark x p ∧ mark y p
def nestedHere (p : P m) := ∃ x, triple x p
def unusual (p : P m) := large p ∨ crowded p ∨ nestedHere p ∨ alone p ∨ Flow.exit p

theorem typical (h : 20≤m) (u : ¬unusual p) (a : clear p) (g : hasExchange p.symm) :
    involution (word p) := by
  unfold unusual at u
  push Not at u
  obtain ⟨l,d,t,e,k⟩ := u
  obtain ⟨x,b⟩ := (Lengths.classify a g).resolve_right l
  replace b := Series.member.mp b
  have y : stable p := by by_contra f;exact k ⟨a,f⟩
  have f := (sm_mark h x p).mpr b
  have z : stable (A x p) := (Safe.exchange (Flow.valid p) y (Flow.actual h b)).1
  have j : ¬exception p := fun r => e ⟨x,p,single.mpr (.inl rfl),b,r⟩
  have i : ¬exception (A x p) := fun r => e ⟨x,_,single.mpr (.inr rfl),f,r⟩
  have v (w) (s : mark w p) : w=x := by by_contra c;exact d ⟨w,x,c,s,b⟩
  have n : ¬triple x p := fun h => t ⟨x,h⟩
  refine ⟨_,single_switch h y j b v n,?_⟩
  have r (w) (s : mark w (A x p)) : w=x := by
    by_contra c
    have m : far x w := by by_contra a;exact i (.inr (.inl ⟨x,w,Ne.symm c,a,f,s⟩))
    exact c (v w ((kept h m p).mp s))
  simpa only [involA h] using single_switch h z i f r (mt (sm_three h x p).mp n)

end
end PetalProbability.Orbit
