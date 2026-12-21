import OrbitBoundary

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def back (W : Bag m) (E : P m → Prop) (p : P m) := ∃ q, runs W p q ∧ E q
def alone (p : P m) := ∃ x, back (two x) (fun q => mark x q ∧ exception q) p
def twoMarks (p : P m) := ∃ x y, x≠y ∧ back (four x y)
    (fun q => mark x q ∧ mark y q ∧ (exception q ∨ hitEither x y q)) p
def nestedMarks (p : P m) := ∃ x, back (six x)
    (fun q => triple x q ∧ (exception q ∨ hitNear x q)) p

theorem lone (h : 20≤m) (a : exit p) (u : ¬immediate p)
    (b : mark x p) (t : ¬triple x p) (v : ∀ y, mark y p → y=x) : alone p := by
  have k {q} (r : runs (two x) p q) :
      mark x q ∧ ¬triple x q ∧ clear q := by
    rcases single.mp r with e|e <;> rw [e]
    · exact ⟨b,t,a.1⟩
    refine ⟨(sm_mark h x p).mpr b,mt (sm_three h x p).mp t,?_⟩
    by_contra l
    exact u ⟨a.1,x,b,(changes h x a.1).mp l⟩
  have closed (q) (l : runs (two x) p q) (e : ¬exception q) (w) (j : Jump q w) :
      runs (two x) p w := by
    obtain ⟨y,d⟩ := j
    have g : y=x := by
      have c := d.elim And.left (fun r => r.1.1)
      by_contra f
      have m : far x y := by by_contra n;exact e (.inr (.inl ⟨x,y,Ne.symm f,n,(k l).1,c⟩))
      apply f
      apply v
      rcases single.mp l with i|i
      · rwa [←i]
      rw [i] at c
      exact (kept h m p).mp c
    subst y
    rcases d with ⟨_,rfl⟩|⟨g,_⟩
    · exact single_closed h l
    exact ((k l).2.1 g).elim
  obtain ⟨q,j,w⟩ := boundary a (single.mpr (.inl rfl)) closed
  exact ⟨x,q,j,(k j).1,w.resolve_right (not_not.mpr (k j).2.2)⟩

theorem multiple (h : 20≤m) (a : exit p) (g : far x y)
    (b : mark x p) (d : mark y p) : twoMarks p := by
  have f := far_ne g
  have closed (q) (t : runs (four x y) p q) (e : ¬exception q) (w) (j : Jump q w) :
      runs (four x y) p w := by
    obtain ⟨r,s⟩ := hold g h b d t
    obtain ⟨z,k⟩ := j
    have m := only_two e r s (k.elim And.left (fun l => l.1.1)) f
    have l := double_closed h g t
    rcases k with ⟨_,rfl⟩|⟨u,_⟩
    · rcases m with rfl|rfl
      · exact l.1
      exact l.2
    apply False.elim
    apply e
    right;right;right
    rcases m with rfl|rfl
    · exact ⟨_,_,f,u,s⟩
    exact ⟨_,_,f.symm,u,r⟩
  obtain ⟨q,t,v⟩ := boundary a (double.mpr (.inl rfl)) closed
  obtain ⟨r,s⟩ := hold g h b d t
  exact ⟨x,y,f,q,t,r,s,v.imp_right (hit_double h a.1 t)⟩

theorem grouped (h : 20≤m) (a : exit p) (b : triple x p) : nestedMarks p := by
  have closed (q) (t : runs (six x) p q) (e : ¬exception q) (w) (j : Jump q w) :
      runs (six x) p w := by
    obtain ⟨y,d⟩ := j
    have g : x=y := by
      by_contra f
      have l := d.elim And.left (fun v => v.1.1)
      exact e (.inr (.inr (.inr ⟨x,y,f,hold_three h b t,l⟩)))
    subst y
    rcases d with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (nested_closed h t).1
    exact (nested_closed h t).2
  obtain ⟨q,t,v⟩ := boundary a (nested.mpr (.inl rfl)) closed
  exact ⟨x,q,t,hold_three h b t,v.imp_right (hit_three h a.1 t)⟩

theorem all_cases (h : 20≤m) (a : exit p) (u : ¬immediate p) :
    exception p ∨ alone p ∨ twoMarks p ∨ nestedMarks p := by
  by_cases e : exception p
  · exact .inl e
  have k : ¬large p := fun d => e (.inl d)
  have g : ∃ x, mark x p := by
    by_contra! n
    have v : Shield (fun q => q=p) := by
      refine ⟨fun q d => d.symm ▸ a.1,fun q d => d.symm ▸ k,?_⟩
      rintro _ _ rfl ⟨x,t⟩
      exact (n x (t.elim And.left (fun l => l.1.1))).elim
    exact a.2 (v.safe rfl)
  obtain ⟨x,b⟩ := g
  by_cases t : triple x p
  · exact .inr (.inr (.inr (grouped h a t)))
  by_cases r : ∀ y, mark y p → y=x
  · exact .inr (.inl (lone h a u b t r))
  push Not at r
  obtain ⟨y,l,m⟩ := r
  have f : far x y := by by_contra z;exact e (.inr (.inl ⟨x,y,m.symm,z,b,l⟩))
  exact .inr (.inr (.inl (multiple h a f b l)))

end
end PetalProbability.Orbit
