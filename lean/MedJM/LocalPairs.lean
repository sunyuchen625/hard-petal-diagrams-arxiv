import LocalPanel

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

def NoHole (D : Finset (H m)) (p : P m) :=
  ∀ x∉D, ∀ u∈D, ∀ v∈D, u≠v → near (p x) (p u) → ¬near (p x) (p v)
def endsOf (i : H m) : Finset (H m) := {i,i+1}
theorem read_edge (i : H m) : Reads (endsOf i) (edge i) := adjacent_reads _ _
theorem edge_any (a : edge i p) (b : x∈endsOf i) (k : y∈endsOf i) (t : x≠y) :
    near (p x) (p y) := by
  simp only [endsOf,mem_insert,mem_singleton] at b k
  rcases b with rfl|rfl <;> rcases k with rfl|rfl
  · contradiction
  · exact a
  · exact (near_symm ..).mp a
  contradiction

theorem first (a : loose D i) : ∃ x∈endsOf i, x∉D := by
  rcases a with t|t
  · exact ⟨_,mem_insert_self ..,t⟩
  exact ⟨_,mem_insert_of_mem (mem_singleton_self _),t⟩

theorem unique (d : i≠j) : ∃ x∈endsOf i, x∉endsOf j :=
  first (D:=endsOf j) (unusual (a:=U i) (b:=U j) (fun e => d (congrArg Prod.snd e)))

theorem split_hit (g : NoHole D p) (d : i≠j) (a : loose D i)
    (b : edge i p) (e : edge j p) :
    loose (D∪endsOf i) j ∨ loose (D∪endsOf j) i := by
  by_contra! v
  have f (i j : H m) (l : ¬loose (D∪endsOf j) i) (x : H m) (k : x∈endsOf i) (t : x∉endsOf j) : x∈D := by
    simp only [loose,not_or,not_not] at l
    have w : x∈D∪endsOf j := (mem_insert.mp k).elim (fun h => h.symm ▸ l.1)
      (fun h => (mem_singleton.mp h).symm ▸ l.2)
    exact (mem_union.mp w).resolve_right t
  obtain ⟨x,o,t⟩ := first a
  obtain ⟨u,h,k⟩ := unique d
  obtain ⟨z,r,l⟩ := unique d.symm
  have y : x∈endsOf j := by by_contra w;exact t (f _ _ v.2 x o w)
  exact g x t u (f _ _ v.2 _ h k) z (f _ _ v.1 _ r l) (fun w => k (w.symm ▸ r))
    (edge_any b o h (fun w => k (w ▸ y))) (edge_any e y r (fun w => l (w ▸ o)))

theorem two (h : 20≤m) (d : D.card≤15) (f : Free s D)
    (a : loose D i) (b : loose (D∪endsOf i) j) :
    avg s (fun p => bit (edge i p ∧ edge j p)) ≤ 16/(N m)^2 := by
  have g := f.keep (read_edge i)
  have k : (endsOf i).card≤2 := card_le_two
  have t := card_union_le D (endsOf i)
  have e := either h g (by omega) (apart j).symm b
  have l := either h f (by omega) (apart i).symm a
  simp only [←and_mul]
  rw [Chance.restrict]
  have := pos m
  exact (mul_le_mul l e (lower (fun _ _ => nn _)) (by positivity)).trans_eq (by ring)

theorem double (h : 20≤m) (d : D.card≤15) (f : Free s D) (w : ∀ p∈s, NoHole D p)
    (k : i≠j) (a : loose D i) (b : loose D j) :
    avg s (fun p => bit (edge i p ∧ edge j p)) ≤ 16/(N m)^2 := by
  by_cases u : ∃ p∈s, edge i p ∧ edge j p
  · obtain ⟨p,r,l,t⟩ := u
    rcases split_hit (w p r) k a l t with v|v
    · exact two h d f a v
    exact (same (fun _ _ => congrArg bit (propext and_comm))).trans_le (two h d f b v)
  have := pos m
  exact le_const (by positivity) fun p r => by rw [no (fun e => u ⟨p,r,e⟩)];positivity

end
end PetalProbability.Local
