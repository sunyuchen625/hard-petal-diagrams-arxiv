import PrintedPlus
import PrintedMinus

namespace HardPetal.MedJM.Columns
open Omega
variable {k j a b r t u v ℓ d : ℕ}
set_option maxHeartbeats 5000000

theorem plus_candidates_iff (h : 3≤k) :
    CandidateAt (4*k+1) (plusEdge k) u v ↔ ∃ t ℓ d a b, BlockPlus k u v t ℓ d a b := by
  rw [plus_table_one h]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,e,rfl,rfl⟩|⟨i,e,rfl,rfl⟩|⟨e,rfl,rfl⟩)
    · exact ⟨_,_,_,_,_,.row0⟩
    · exact ⟨_,_,_,_,_,.row1⟩
    · exact ⟨_,_,_,_,_,.row2 e⟩
    · exact ⟨_,_,_,_,_,.row3 e⟩
    · exact ⟨_,_,_,_,_,.row4 e⟩
  rintro ⟨t,l,d,a,b,x⟩
  cases x with
  | row0 => exact .inl ⟨rfl,rfl⟩
  | row1 => exact .inr (.inl ⟨rfl,rfl⟩)
  | row2 e => exact .inr (.inr (.inl ⟨_,e,rfl,rfl⟩))
  | row3 e => exact .inr (.inr (.inr (.inl ⟨_,e,rfl,rfl⟩)))
  | row4 e => exact .inr (.inr (.inr (.inr ⟨e,rfl,rfl⟩)))

theorem minus_candidates_iff (h : 5≤k) :
    CandidateAt (4*k-1) (minusEdge k) u v ↔ ∃ t ℓ d a b, BlockMinus k u v t ℓ d a b := by
  rw [minus_table_one h]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨i,e,rfl,rfl⟩|⟨i,f,e,rfl,rfl⟩)
    · exact ⟨_,_,_,_,_,.row0⟩
    · exact ⟨_,_,_,_,_,.row1 e⟩
    · exact ⟨_,_,_,_,_,.row2 f e⟩
  rintro ⟨t,l,d,a,b,x⟩
  cases x with
  | row0 => exact .inl ⟨rfl,rfl⟩
  | row1 e => exact .inr (.inl ⟨_,e,rfl,rfl⟩)
  | row2 f e => exact .inr (.inr ⟨_,f,e,rfl,rfl⟩)

def pair (x : ℕ × ℕ) (a b : ℕ) :=
  x=(a,b) ∨ x=(b,a)

def data (N : ℕ) (E : ℕ → ℕ × ℕ) (u v t ℓ d a b : ℕ) :=
  let gap := v-u-2
  let s := if gap%2=0 then u+2 else v+2
  let final := if b+1=N then 0 else b+1
  u+1<v ∧ v<N ∧ a+1<b ∧ b<N ∧
  (pair (E u) a final ∧ pair (E v) (a+1) b ∨
   pair (E v) a final ∧ pair (E u) (a+1) b) ∧
  ℓ=(if gap%2=0 then gap else N-4-gap) ∧
  t=s+d ∧ t<N ∧ d%2=0 ∧ d+2≤ℓ ∧
  ((a+1<(E t).1 ∧ (E t).1<b) ↔ ¬(a+1<(E t).2 ∧ (E t).2<b)) ∧
  Separates (E u) (E t) ∧ Separates (E v) (E t)

theorem properties {N : ℕ} {E : ℕ → ℕ × ℕ} (h : N%2=1)
    (x : data N E u v t ℓ d a b) :
    BlocksAt N E u v t ∧
    (∀ i<N, Paired N i u → Paired N i v → Paired N i t) ∧
    d=(t+N-(if (v-u-2)%2=0 then u+2 else v+2))%N := by
  unfold data at x
  dsimp only at x
  obtain ⟨l,g,i,j,k,m,e,f,p,q,y,z⟩ := x
  have a₀ : OnEvenArc u v t := by
    unfold OnEvenArc
    split at e <;> split at m <;> omega
  refine ⟨⟨f,a₀,z⟩,fun _ c d m => paired_of_evenArc h c (by omega) g f d m a₀,?_⟩
  · rw [show t+N-(if (v-u-2)%2=0 then u+2 else v+2)=N+d by omega,
      Nat.mod_eq_sub_mod (by omega),Nat.add_sub_cancel_left,Nat.mod_eq_of_lt (by omega)]

end HardPetal.MedJM.Columns
