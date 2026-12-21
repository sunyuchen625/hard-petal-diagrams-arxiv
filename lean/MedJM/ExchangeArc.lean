import ExchangeWitness

namespace HardPetal.Exchange
open Omega
variable {p q : Word} {N b j r u v m w t : ℕ}

/-- Take one of the two complementary lists after erasing the two edges. -/
def start (N u v : ℕ) := if u%2=v%2 then u+2 else (v+2)%N

def size (N u v : ℕ) := if u%2=v%2 then v-u-2 else N-2-(v-u)

theorem arc_size (o : N%2=1) (d : DisjointEdges N u v) :
    size N u v % 2 = 0 ∧ size N u v+4 ≤ N ∧ (N-4-size N u v)%2=1 := by
  unfold DisjointEdges at d
  unfold size
  split <;> omega

theorem wrap (n : u<N+N) : u%N = if u<N then u else u-N := by
  split
  · apply Nat.mod_eq_of_lt;omega
  rw [Nat.mod_eq_sub_mod (by omega : N≤u),Nat.mod_eq_of_lt (by omega : u-N<N)]

theorem arc_index (d : DisjointEdges N u v) :
    OnFullEvenArc N u v t ↔ ∃ j, 2*j+1<size N u v ∧ t=(start N u v+2*j)%N := by
  unfold DisjointEdges at d
  unfold OnFullEvenArc size start
  rw [wrap (by omega : v+2<N+N)]
  by_cases a : u%2=v%2
  · simp only [a,ite_true,ne_eq,not_true_eq_false,false_and,or_false,true_and]
    constructor
    · intro h
      refine ⟨(t-(u+2))/2,by omega,?_⟩
      rw [Nat.mod_eq_of_lt (by omega : u+2+2*((t-(u+2))/2)<N)];omega
    rintro ⟨j,h,rfl⟩
    rw [Nat.mod_eq_of_lt (by omega : u+2+2*j<N)]
    omega
  simp only [a,ite_false,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  let l := if v+2<N then v+2 else v+2-N
  have x : l<N := by dsimp [l];split <;> omega
  constructor
  · intro h
    change t<N ∧ (let k := if l≤t then t-l else t+N-l; k+1<N-2-(v-u) ∧ k%2=0) at h
    let y := if l≤t then t-l else t+N-l
    have z : y+1<N-2-(v-u) ∧ y%2=0 := h.2
    refine ⟨y/2,by omega,?_⟩
    change t=(l+2*(y/2))%N
    rw [wrap (by omega : l+2*(y/2)<N+N)]
    unfold y
    unfold y at z
    split_ifs at z ⊢ <;> omega
  rintro ⟨j,h,e⟩
  change t=(l+2*j)%N at e
  rw [wrap (by omega : l+2*j<N+N)] at e
  change t<N ∧ (let k := if l≤t then t-l else t+N-l; k+1<N-2-(v-u) ∧ k%2=0)
  dsimp only
  split at e <;> split <;> omega

end HardPetal.Exchange
