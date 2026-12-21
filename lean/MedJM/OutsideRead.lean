import OutsideStandard

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

open Space
namespace Drawing
variable (p : Drawing n K)

def oriented : Drawing n K :=
  if 0<det (p.L 0) (p.R 0) then p else p.reverse

theorem oriented_turn : 0<det (p.oriented.L 0) (p.oriented.R 0) := by
  unfold oriented
  split
  · assumption
  rename_i h
  exact p.reverse_turn (lt_of_le_of_ne (not_lt.mp h) (p.turn (by omega)))

def read : Word := scan (2*n+1) p.oriented.height

theorem left_to_right (h : 0<det (p.L 0) (p.R 0)) :
    p.read=scan (2*n+1) p.height := by rw [read,oriented,ite_eq_left h]

theorem right_to_left (h : det (p.L 0) (p.R 0)<0) :
    p.read=scan (2*n+1) (rewind n p.height) := by
  rw [read,oriented,ite_eq_right h.not_gt];rfl

theorem reads : Star.Reads p.read K :=
  .inr ⟨n,p.oriented.forward p.oriented_turn,rfl⟩

theorem center_eq : p.oriented.center=p.center := by unfold oriented;split <;> rfl

/-- Start with the actual unlabelled polygon and read the heights
in the direction in which the petals turn counterclockwise. -/
theorem unlabelled :
    IsPetalWord p.read ∧ p.read.length=2*n+1 ∧
    (∀ i<2*n+1, p.read[i]! = rank (2*n+1) p.oriented.height i) ∧
    (∀ i<2*n+1, ∀ j<2*n+1, p.read[i]! ≤ p.read[j]! ↔
      p.oriented.height i ≤ p.oriented.height j) ∧
    {x∈K | view x=p.center}=range (fun i : Fin (2*n+1) => over p.center (p.oriented.height i)) ∧
    Function.Injective (fun i : Fin (2*n+1) => over p.center (p.oriented.height i)) ∧
    (∀ a∈K, ∀ b∈K, view a=view b → view a≠p.center → a=b) ∧
    Poly K ∧ Knot K ∧ Iso K (Petal.curve p.read) ∧ Spherical K (Petal.curve p.read) := by
  rw [←p.center_eq]
  exact (p.oriented.forward p.oriented_turn).unlabelled

end Drawing

variable {w p q : Word}

def Diagram (w : Word) (K : Set V) :=
  (w=[0] ∧ SimpleLoop K) ∨ ∃ n, ∃ p : Drawing n K, p.read=w

theorem Diagram.reads (a : Diagram w K) : Star.Reads w K := by
  rcases a with t|⟨n,p,rfl⟩
  · exact .inl t
  exact p.reads

theorem standard_reading (v : IsPetalWord w) (a : 1≤n) (l : w.length=2*n+1) :
    ∃ p : Drawing n (display n (heights w)), p.read=w := by
  have h : Row (2*n+1) (heights w) := by rw [←l];exact row_height v
  let p := input (standard a (heights w)).toPicture a h
  let q := of_raw p (model_clear a h)
  have f : 0<det (q.L 0) (q.R 0) := p.local_order.positive _ (by omega)
  exact ⟨q,(q.left_to_right f).trans (read_back l v (standard a _))⟩

theorem canonical (v : IsPetalWord w) : Diagram w (Petal.curve w) := by
  by_cases g : w.length=1
  · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp g
    have u := v.mem_lt (x:=i) (by simp)
    simp at u
    subst i
    exact .inl ⟨rfl,of_loop square⟩
  obtain ⟨a,b⟩ := Petal.size v g
  rw [curve,ite_eq_right g]
  exact .inr ⟨_,standard_reading v a b⟩

end
end HardPetal.Petal.Fill.Outside
