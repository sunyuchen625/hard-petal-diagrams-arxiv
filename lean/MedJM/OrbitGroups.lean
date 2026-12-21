import OrbitRelations

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

abbrev Bag (m : ℕ) := Finset (Motion m)
def runs (W : Bag m) (p q : P m) := ∃ e∈W, q=e p
def idM (m : ℕ) : Motion m := Equiv.refl _
def two (x : H m) : Bag m := {idM m,A x}
def four (x y : H m) : Bag m := {idM m,A x,A y,(A y).trans (A x)}
def six (x : H m) : Bag m :=
  {idM m,A x,B x,(B x).trans (A x),(A x).trans (B x),((A x).trans (B x)).trans (A x)}
theorem size_two (x : H m) : (two x).card≤2 := card_le_two
theorem size_four (x y : H m) : (four x y).card≤4 := by
  unfold four;exact (card_insert_le ..).trans (Nat.add_le_add_right card_le_three _)
theorem size_six (x : H m) : (six x).card≤6 := by
  unfold six
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    ((card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
      (Nat.add_le_add_right card_le_three _)) _)) _)

theorem single : runs (two x) p q ↔ q=p ∨ q=A x p := by simp [runs,two,idM]
theorem double : runs (four x y) p q ↔ q=p ∨ q=A x p ∨ q=A y p ∨ q=A x (A y p) := by
  simp [runs,four,idM]
theorem nested : runs (six x) p q ↔
    q=p ∨ q=A x p ∨ q=B x p ∨ q=A x (B x p) ∨ q=B x (A x p) ∨ q=A x (B x (A x p)) := by
  simp [runs,six,idM]

theorem single_closed (h : 20≤m) (t : runs (two x) p q) :
    runs (two x) p (A x q) := by
  rcases single.mp t with rfl|rfl
  · exact single.mpr (.inr rfl)
  exact single.mpr (.inl (involA h ..))

theorem double_closed (h : 20≤m) (r : far x y) (t : runs (four x y) p q) :
    runs (four x y) p (A x q) ∧ runs (four x y) p (A y q) := by
  rw [double,double]
  rcases double.mp t with e|e|e|e <;> rw [e] <;> simp only [involA h,←commute h r]
  all_goals simp only [true_or,or_true,and_self]

theorem nested_closed (h : 20≤m) (t : runs (six x) p q) :
    runs (six x) p (A x q) ∧ runs (six x) p (B x q) := by
  rw [nested,nested]
  rcases nested.mp t with e|e|e|e|e|e <;> rw [e] <;> simp only [involA h,involB h,braid h]
  all_goals simp only [true_or,or_true,and_self]

end
end PetalProbability.Orbit
