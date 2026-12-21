import TrailComposite
import CoverPair

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Chords Block Omega
noncomputable section
open scoped Classical

/-- Nonempty vertex covers. A vertex is named by its (unique) height.
The test quantifies over all cuts, including the closing edge. -/
def VertexCover (p : Word) (s : Finset ℕ) :=
  s.Nonempty ∧ (∀ x∈s, x∈p) ∧
    ∀ a b t, CyclicEq p (a::b::t) → oddRuns (side a b) t=1 → a∈s ∨ b∈s

def Sizes (p : Word) (n : ℕ) :=
  ∃ v : Word, below p v ∧ 0<v.length ∧ covers p v ∧ v.length=n

theorem has_cover (g : IsPetalWord p) : ∃ n, Sizes p n := by
  refine ⟨_,alternate p,fun _ h => g.mem_lt (alt_mem h),?_,alt_cover p,rfl⟩
  rw [alt_size]
  have := g.1
  omega

def coverNumber (p : Word) (g : IsPetalWord p) := Nat.find (has_cover g)

theorem size_least (g : IsPetalWord p) :
    IsLeast {n | Sizes p n} (coverNumber p g) :=
  ⟨Nat.find_spec (has_cover g),fun _ h => Nat.find_min' (has_cover g) h⟩

theorem as_list (g : IsPetalWord p) {s : Finset ℕ} (a : VertexCover p s) :
    Sizes p s.card := by
  refine ⟨s.toList,fun x h => g.mem_lt (a.2.1 x (Finset.mem_toList.mp h)),?_,?_,
    Finset.length_toList _⟩
  · rw [Finset.length_toList,Finset.card_pos]; exact a.1
  intro x y t e f
  simpa using a.2.2 x y t e f

theorem as_set (g : IsPetalWord p) (b : below p v)
    (a : 0<v.length) (c : covers p v) : VertexCover p v.toFinset := by
  refine ⟨?_,?_,?_⟩
  · cases v with
    | nil => contradiction
    | cons x t => exact ⟨x,by simp⟩
  · intro x m
    obtain ⟨l,r,t,_⟩ := circle g (b x (List.mem_toFinset.mp m))
    rw [t]
    simp
  intro x y t e f
  simpa using c x y t e f

theorem cover_least (g : IsPetalWord p) :
    IsLeast {n | ∃ s, VertexCover p s ∧ s.card=n} (coverNumber p g) := by
  obtain ⟨v,b,a,c,f⟩ := (size_least g).1
  have h := as_set g b a c
  have d := (size_least g).2 (as_list g h)
  refine ⟨⟨_,h,le_antisymm ((List.toFinset_card_le v).trans f.le) d⟩,?_⟩
  rintro i ⟨s,l,rfl⟩
  exact (size_least g).2 (as_list g l)

theorem cover_bounds (g : IsPetalWord p) :
    0<coverNumber p g ∧ coverNumber p g≤(p.length+1)/2 := by
  obtain ⟨v,_,a,_,e⟩ := (size_least g).1
  refine ⟨a.trans_le e.le,(size_least g).2
    ⟨alternate p,fun _ h => g.mem_lt (alt_mem h),?_,alt_cover p,alt_size p⟩⟩
  rw [alt_size];have := g.1;omega

theorem cover_one (g : IsPetalWord p) : coverNumber p g=1 ↔ OneCover p := by
  constructor
  · intro j
    obtain ⟨v,b,_,c,f⟩ := (size_least g).1
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (f.trans j)
    exact ⟨x,b _ (by simp),c⟩
  rintro ⟨x,h,c⟩
  exact le_antisymm ((size_least g).2
    ⟨[x],by simpa [below],by simp,c,rfl⟩) (cover_bounds g).1

theorem first_by_cover (g : IsPetalWord p) (l : p.length+8*coverNumber p g≤N) (o : N%2=1) :
    ∃ w, FourAt p w N := by
  obtain ⟨v,b,a,c,f⟩ := (size_least g).1
  exact covered g b c a (by rwa [f]) o

end
end HardPetal.Trail
