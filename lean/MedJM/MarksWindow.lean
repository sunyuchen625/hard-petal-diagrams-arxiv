import MarksFree

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

/-- Offset in a cyclic interval. The internal index r is x−1 in Section S4. -/
def atN (x : H m) (k : ℕ) := x+(Fin.ofNat (2*m+5) k)
scoped infixl:68 " ▹ " => PetalProbability.Marks.atN
theorem at0 (x : H m) : x▹0=x := by simp [atN]
theorem at1 (x : H m) : x▹1=x+1 := by rfl
theorem step (x : H m) (k : ℕ) : (x▹k)+1=x▹(k+1) := by rw [atN,atN,add_assoc,Fin.ofNat_add,Fin.val_one]
theorem span (x : H m) (j k : ℕ) : x▹j▹k=x▹(j+k) := by
  rw [atN,atN,atN,add_assoc,Fin.ofNat_add]
  congr 1
  apply Fin.ext
  simp only [Fin.val_ofNat,Nat.add_mod_mod]
theorem at_eq {j k : ℕ} (h : 20≤m) (x : H m) (a : j≤40) (b : k≤40) :
    x▹j=x▹k ↔ j=k := by
  constructor
  · intro g
    have r := congrArg Fin.val (add_left_cancel (show x+(Fin.ofNat (2*m+5) j)=x+(Fin.ofNat (2*m+5) k) from g))
    rwa [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (show j<2*m+5 by omega),
      Nat.mod_eq_of_lt (show k<2*m+5 by omega)] at r
  rintro rfl;rfl

theorem neq {j k : ℕ} (h : 20≤m) (x : H m) (a : j≤40) (b : k≤40) (d : j≠k) :
    x▹j≠x▹k := mt (at_eq h x a b).mp d
theorem at_inj (k : ℕ) : Function.Injective (fun x : H m => x▹k) :=
  fun _ _ t => add_right_cancel t

def window (x : H m) := five (x▹3) (x▹1) (x▹5) (x▹2) (x▹4)
def mark (x : H m) (p : P m) :=
  pair (x▹3) (x▹1) (x▹5) p ∧ pair (x▹3) (x▹2) (x▹4) p
def room (x : H m) := twice (x▹3) (x▹1) (x▹5) (x▹2) (x▹4)

theorem mem_room : p∈room x ↔ mark x p := in_twice
theorem panel (x : H m) : room x=univ.filter (mark x) := by ext;simp [mem_room]
theorem samples (x : H m) : Free (room x) (window x) := pins ..
theorem shape (h : 20≤m) (x : H m) : Five (x▹3) (x▹1) (x▹5) (x▹2) (x▹4) := by
  constructor <;> apply neq h <;> decide

theorem mark_prob (h : 20≤m) (x : H m) :
    Pr (mark x)=1/((N m-2)*(N m-4)) := (shape h x).probability h

theorem in_window {k : ℕ} (h : 20≤m) (d : k≤40) : x▹k∈window x ↔ 1≤k ∧ k≤5 := by
  simp only [window,five,mem_insert,mem_singleton,at_eq h x d (show 1≤40 by decide),
    at_eq h x d (show 2≤40 by decide),at_eq h x d (show 3≤40 by decide),
    at_eq h x d (show 4≤40 by decide),at_eq h x d (show 5≤40 by decide)]
  omega

theorem window_eq (x : H m) : i∈window x ↔ ∃ k, 1≤k ∧ k≤5 ∧ i=x▹k := by
  simp only [window,five,mem_insert,mem_singleton]
  constructor
  · rintro (e|e|e|e|e)
    · exact ⟨3,by decide,by decide,e⟩
    · exact ⟨1,by decide,by decide,e⟩
    · exact ⟨5,by decide,by decide,e⟩
    · exact ⟨2,by decide,by decide,e⟩
    exact ⟨4,by decide,by decide,e⟩
  rintro ⟨k,t,u,rfl⟩
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp

theorem solid (h : 20≤m) (x : H m) : Solid (window x) := by
  intro q g u e v l d b f
  change near q u at b
  change near q v at f
  rcases b with rfl|rfl <;> rcases f with f|f
  · exact d f.symm
  · obtain ⟨k,a,b,rfl⟩ := (window_eq x).mp l
    rw [step] at f
    rw [f,step] at e
    rw [f] at g
    exact g ((in_window h (by omega)).mpr (by
      obtain ⟨_,_⟩ := (in_window h (by omega)).mp e;omega))
  · obtain ⟨k,a,b,rfl⟩ := (window_eq x).mp e
    rw [step] at g f
    rw [f,step] at l
    exact g ((in_window h (by omega)).mpr (by
      obtain ⟨_,_⟩ := (in_window h (by omega)).mp l;omega))
  exact d (add_right_cancel f)

end
end PetalProbability.Marks
