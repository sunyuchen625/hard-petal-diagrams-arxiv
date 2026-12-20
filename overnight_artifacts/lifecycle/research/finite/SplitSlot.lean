import EdgeCount

/-! Disintegrate over the position of the height immediately above p 0.
Reversal sends each fibre onto the forward-adjacency fibre, which is
only one half of the undirected local event. -/
namespace PetalProbability.Switch
open Finset
open scoped Classical
variable {m : ℕ} {p : Cycle m} {d : Height m}

def whereNext (p : Cycle m) := p.symm (p 0+1)
def sector (d : Height m) : Finset (Cycle m) := univ.filter fun p => whereNext p=d
def indices (m : ℕ) : Finset (Height m) := univ.erase 0
def active (m : ℕ) : Finset (Height m) := ((indices m).erase 1).erase (last m)

theorem in_sector : p ∈ sector d ↔ p d=p 0+1 := by
  rw [sector,mem_filter,whereNext]
  simp only [mem_univ,true_and]
  constructor
  · rintro rfl; simp
  · intro e; rw [← e]; simp

theorem indices_card (m : ℕ) : (indices m).card=2*m+4 := by
  simp [indices,card_erase_of_mem,Height]

theorem active_card (m : ℕ) : (active m).card=2*m+2 := by
  have a : (1:Height m) ∈ indices m := mem_erase.mpr ⟨(idx m).1,mem_univ _⟩
  have b : last m ∈ (indices m).erase 1 := mem_erase.mpr
    ⟨(idx m).2.2.symm,mem_erase.mpr ⟨(idx m).2.1,mem_univ _⟩⟩
  rw [active,card_erase_of_mem b,card_erase_of_mem a,indices_card]
  omega

theorem next_ne (p : Cycle m) : whereNext p≠0 := by
  intro e
  have h:=congrArg p e
  rw [whereNext,p.apply_symm_apply] at h
  exact (idx m).1 (add_left_cancel (h.trans (add_zero _).symm))

theorem partition (f : Cycle m → ℝ) :
    (∑ d ∈ indices m, ∑ p ∈ sector d, f p) = ∑ p, f p := by
  exact sum_fiberwise_of_maps_to (g:=whereNext) (s:=univ)
    (fun p _ => mem_erase.mpr ⟨next_ne p,mem_univ _⟩) f

theorem split_slots (f : Height m → ℝ) :
    (∑ d ∈ indices m, f d) = f 1+f (last m)+∑ d ∈ active m, f d := by
  have a : (1:Height m) ∈ indices m := mem_erase.mpr ⟨(idx m).1,mem_univ _⟩
  have b : last m ∈ (indices m).erase 1 := mem_erase.mpr
    ⟨(idx m).2.2.symm,mem_erase.mpr ⟨(idx m).2.1,mem_univ _⟩⟩
  rw [← add_sum_erase _ f a,← add_sum_erase _ f b,active,add_assoc]

theorem transport (h : d≠0) (f : Cycle m → ℝ) :
    (∑ p ∈ sector d, f (turn p d)) = ∑ p ∈ sector (1:Height m), f p := by
  let e : Equiv.Perm (Cycle m) := Function.Involutive.toPerm (fun p => turn p d)
    (fun p => turn_twice p d)
  refine sum_equiv e ?_ (fun _ _ => rfl)
  intro p
  change p ∈ sector d ↔ turn p d ∈ sector (1:Height m)
  rw [in_sector,in_sector,turn,Equiv.trans_apply,Equiv.trans_apply,rev_zero,rev_one h]

theorem sector_size (h : d≠0) : (sector d).card=(sector (1:Height m)).card := by
  have e:=transport h (fun _ => (1:ℝ))
  simpa using e

theorem mass (m : ℕ) :
    (Fintype.card (Cycle m):ℝ)=(2*(m:ℝ)+4)*(sector (1:Height m)).card := by
  have e:=partition (m:=m) (fun _ => (1:ℝ))
  have s : (∑ d ∈ indices m, ((sector d).card:ℝ)) =
      ∑ _ ∈ indices m, ((sector (1:Height m)).card:ℝ) :=
    sum_congr rfl (fun _ hd => by rw [sector_size (mem_erase.mp hd).1])
  simp at e
  rw [← e,s,sum_const,nsmul_eq_mul,indices_card]
  push_cast
  rfl

def after (p : Cycle m) := turn p (whereNext p)

theorem after_sum (f : ℕ → ℝ) :
    (∑ p : Cycle m, f (count (after p))) =
      (2*(m:ℝ)+4)*∑ p ∈ sector (1:Height m), f (count p) := by
  rw [← partition]
  calc
    _ = ∑ _ ∈ indices m, ∑ p ∈ sector (1:Height m), f (count p) := by
      apply sum_congr rfl
      intro d hd
      refine Eq.trans ?_ (transport (mem_erase.mp hd).1 (fun p => f (count p)))
      apply sum_congr rfl
      intro p hp
      simp only [after,(mem_filter.mp hp).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,indices_card]; push_cast; rfl

end PetalProbability.Switch
#print axioms PetalProbability.Switch.mass
#print axioms PetalProbability.Switch.after_sum
