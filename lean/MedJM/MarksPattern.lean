import MarksLinks

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

structure Specifies (A : P m → Prop) (G : Pattern m) (k : ℕ) : Prop where
  ok : valid G
  number : G.card=k
  yields : ∀ p, A p → realize G p

variable {A B : P m → Prop} {G L : Pattern m} {k l : ℕ}

theorem Specifies.cost (t : Specifies A G k) (h : 20≤m) (a : k≤10) :
    Pr A ≤ scale m k := by
  rw [←t.number]
  exact costs h t.ok (by rw [t.number];exact a) t.yields

theorem Specifies.pull (t : Specifies A G k) (r : ∀ p, B p → A p) :
    Specifies B G k := ⟨t.ok,t.number,fun p e => t.yields p (r p e)⟩

theorem Specifies.and (t : Specifies A G k) (s : Specifies B L l) (d : Disjoint G L) :
    Specifies (fun p => A p ∧ B p) (G∪L) (k+l) := by
  refine ⟨fun i g => (mem_union.mp g).elim (t.ok i) (s.ok i),by rw [card_union_of_disjoint d,
      t.number,s.number],?_⟩
  exact fun p a i b => (mem_union.mp b).elim (t.yields _ a.1 i) (s.yields _ a.2 i)

theorem Specifies.extra (t : Specifies A G k) {e : Link m} (d : e∉G) (w : short e) :
    Specifies (fun p => A p ∧ has p e) (insert e G) (k+1) := by
  refine ⟨fun i a => (mem_insert.mp a).elim (fun k => k.symm ▸ w) (t.ok i),
    by rw [card_insert_of_notMem d,t.number],?_⟩
  exact fun p a i b => (mem_insert.mp b).elim (fun k => k.symm ▸ a.2) (t.yields p a.1 i)

def core (x : H m) : Pattern m := {(x▹1,4),(x▹2,2)}
theorem specifies (x : H m) : Specifies (mark x) (core x) 2 := by
  refine ⟨?_,by simp [core],?_⟩
  · intro e t
    simp only [core,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl <;> simp [short]
  intro p l e t
  simp only [core,mem_insert,mem_singleton] at t
  rcases t with rfl|rfl
  · change near (p (x▹1)) (p (x▹1▹4))
    rw [span];exact pair_near l.1
  change near (p (x▹2)) (p (x▹2▹2))
  rw [span];exact pair_near l.2

theorem distinct (d : x≠y) : Disjoint (core x) (core y) := by
  apply disjoint_left.mpr
  intro e a b
  simp only [core,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> simp [show x▹1≠y▹1 from (at_inj _).ne d,
    show x▹2≠y▹2 from (at_inj _).ne d] at b

theorem together (h : 20≤m) (k : x≠y) :
    Pr (fun p => mark x p ∧ mark y p) ≤ scale m 4 :=
  ((specifies x).and (specifies y) (distinct k)).cost h (by decide)

theorem third (h : 20≤m) (a : x≠y) (b : z≠x) (d : z≠y) :
    Pr (fun p => mark x p ∧ mark y p ∧ mark z p) ≤ scale m 6 := by
  exact ((specifies x).and ((specifies y).and (specifies z) (distinct d.symm))
    (disjoint_union_right.mpr ⟨distinct a,distinct b.symm⟩)).cost h (by decide)

def unit (x : H m) : Link m := (x,1)
theorem unit_free (y x : H m) : unit y∉core x := by simp [unit,core]
theorem unit_edge (p : P m) (x : H m) : has p (unit x) ↔ edge x p := by
  change near (p x) (p (x▹1)) ↔ _
  rw [at1];rfl

end
end PetalProbability.Marks
