import LocalCondition

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

def pair (z a b : H m) (p : P m) := Match p z a b
def adj (x y : H m) (p : P m) := near (p x) (p y)
def freq (s : Panel m) (x y : H m) := avg s (fun p => bit (adj x y p))
def sole (z a b : H m) := univ.filter (pair z a b)
def twice (z a b u v : H m) := (sole z a b).filter (pair z u v)

theorem in_sole : p∈sole z a b ↔ Match p z a b := by simp [sole,pair]
theorem in_twice : p∈twice z a b u v ↔ Match p z a b ∧ Match p z u v := by
  simp [twice,in_sole,pair]
theorem sym (s : Panel m) (x y : H m) : freq s x y=freq s y x :=
  same fun _ _ => congrArg bit (propext (near_symm ..))
theorem reads_pair (z a b : H m) : Reads {z,a,b} (pair z a b) := by
  intro p q e
  rw [pair,pair,Match,Match,e z (by simp),e a (by simp),e b (by simp)]
theorem reads_adj (x y : H m) : Reads {x,y} (adj x y) := adjacent_reads _ _
theorem free_sole (z a b : H m) : Free (sole z a b) {z,a,b} := by
  simpa [sole] using (full ∅).keep (reads_pair z a b)

theorem pair_one (p : P m) (k : a≠z)
    (g : ∀ i, Match p z a i → i∉S) :
    (∑ i∈Sᶜ, bit (pair z a i p))=1 := by
  obtain ⟨j,e⟩ := mate_any p k
  rw [sum_eq_single_of_mem j (mem_compl.mpr (g j e))]
  · exact yes e
  exact fun i _ d => no (fun w => d (p.injective (pair_unique w e)))

theorem pin_sum (f : Free s S) (e : z∈S) (i : a∈S) (k : a≠z) (j : b∉S)
    (g : ∀ p∈s, ∀ x, Match p z a x → x∉S) {F : P m → ℝ} (r : Reads S F) :
    (N m-S.card)*avg s (fun p => bit (pair z a b p)*F p) = avg s F := by
  have l := expose f j (fun p t => bit (pairedPos (p z) (p a) t)*F p)
    (fun p q w => by rw [w _ e,w _ i,r w])
  refine l.trans (same ?_)
  intro p v
  rw [←sum_mul]
  exact (congrArg (·*F p) (pair_one p k (g p v))).trans (one_mul _)

theorem pin_probability (f : Free s S) (u : s.Nonempty)
    (e : z∈S) (i : a∈S) (k : a≠z) (j : b∉S)
    (g : ∀ p∈s, ∀ x, Match p z a x → x∉S) :
    (N m-S.card)*avg s (fun p => bit (pair z a b p)) = 1 := by
  simpa only [mul_one,const u] using
    pin_sum f e i k j g (F:=fun _ => 1) (fun _ _ _ => rfl)

theorem forget (f : Free s S) (n : s.Nonempty)
    (e : z∈S) (i : a∈S) (k : a≠z) (j : b∉S)
    (g : ∀ p∈s, ∀ x, Match p z a x → x∉S) (r : x∈S) (t : y∈S) :
    freq (s.filter (pair z a b)) x y=freq s x y := by
  have l := pin_sum f e i k j g (F:=fun p => bit (adj x y p))
    (fun _ _ w => congrArg bit (reads_adj _ _ fun j d => w j (show j∈S by
      simp only [mem_insert,mem_singleton] at d;rcases d with rfl|rfl <;> assumption)))
  rw [Chance.restrict,←mul_assoc,pin_probability f n e i k j g,one_mul] at l
  exact l

end
end PetalProbability.Marks
