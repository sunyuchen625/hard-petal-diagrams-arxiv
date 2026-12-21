import FlowAction

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def options : Finset ℕ := {0,1,3,4}
def extra (x : H m) (k : ℕ) : Link m := (x▹k,2)
def out (x : H m) (p : P m) := mark x p ∧ ∃ k∈options, has p (extra x k)
def immediate (p : P m) := clear p ∧ ∃ x, out x p

theorem extra_iff {p : P m} : has p (extra x k) ↔ adj (x▹k) (x▹(k+2)) p := by
  change near (p (x▹k)) (p (x▹k▹2)) ↔ _
  rw [span];rfl

theorem options_mem : k∈options ↔ k=0 ∨ k=1 ∨ k=3 ∨ k=4 := by simp [options]

theorem cases_iff (x : H m) (p : P m) :
    (∃ k∈options, has p (extra x k)) ↔
      adj x (x▹2) p ∨ adj (x▹1) (x▹3) p ∨ adj (x▹3) (x▹5) p ∨ adj (x▹4) (x▹6) p := by
  simp [options,extra_iff,at0]

theorem affected (h : 20≤m) (e : clear p) (w : edge i ((sm x).trans p)) :
    i=x ∨ i=x▹1 ∨ i=x▹2 ∨ i=x▹3 ∨ i=x▹4 ∨ i=x▹5 := by
  by_contra! t
  obtain ⟨a,b,d,u,v,l⟩ := t
  have g := sm_other h x b d v l
  have j : sm x (i+1)=i+1 := sm_other h x
    (by rw [at1];exact fun k => a (add_right_cancel k))
    (by rw [←step x 1];exact fun k => b (add_right_cancel k))
    (by rw [←step x 3];exact fun k => u (add_right_cancel k))
    (by rw [←step x 4];exact fun k => v (add_right_cancel k))
  exact e i (by simpa only [edge,Equiv.trans_apply,g,j] using w)

theorem changes (h : 20≤m) (x : H m) (e : clear p) :
    ¬clear ((sm x).trans p) ↔ ∃ k∈options, has p (extra x k) := by
  obtain ⟨a,b,d,f⟩ := sm_rules h x
  obtain ⟨u,v,l⟩ := sm_fixed h x
  have eqs : (edge x ((sm x).trans p) ↔ adj x (x▹2) p) ∧
      (edge (x▹1) ((sm x).trans p) ↔ edge (x▹1) p) ∧
      (edge (x▹2) ((sm x).trans p) ↔ adj (x▹1) (x▹3) p) ∧
      (edge (x▹3) ((sm x).trans p) ↔ adj (x▹3) (x▹5) p) ∧
      (edge (x▹4) ((sm x).trans p) ↔ edge (x▹4) p) ∧
      (edge (x▹5) ((sm x).trans p) ↔ adj (x▹4) (x▹6) p) := by
    simp only [edge,adj,Equiv.trans_apply,step,←at1 x,u,a]
    norm_num
    simp only [b,d,f,v,l,true_and,and_true]
    exact ⟨near_symm ..,near_symm ..⟩
  obtain ⟨t₀,t₁,t₂,t₃,t₄,t₅⟩ := eqs
  rw [cases_iff,←t₀,←t₂,←t₃,←t₅]
  unfold clear
  push Not
  constructor
  · rintro ⟨i,w⟩
    rcases affected h e w with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl w
    · exact (e _ (t₁.mp w)).elim
    · exact .inr (.inl w)
    · exact .inr (.inr (.inl w))
    · exact (e _ (t₄.mp w)).elim
    exact .inr (.inr (.inr w))
  rintro (w|w|w|w) <;> exact ⟨_,w⟩

theorem immediate_exit (h : 20≤m) (e : immediate p) : exit p := by
  obtain ⟨c,x,v,t⟩ := e
  exact loses h c v ((changes h x c).mpr t)

end
end PetalProbability.Flow
