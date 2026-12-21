import DinnerCount

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev n (m : ℕ) := 2*m+5

def arc (i : H m) : Edge m := (i,i+1)
def edges (S : Finset (H m)) := S.image arc
def runs (S : Finset (H m)) := S.filter fun i => i+1∈S

variable {S : Finset (H m)} {x i : H m}

theorem size (m : ℕ) : (n m:ℝ)=N m := by simp [n,N]
theorem msize (m : ℕ) : (M m:ℝ)=N m-1 := by unfold M N;push_cast;ring

theorem pick (e : S.Nonempty) (h : S.card<n m) :
    ∃ x∈S, ∀ i∈S, i+1≠x := by
  by_contra! g
  obtain ⟨a,k⟩ := e
  have every (j : ℕ) : a-Fin.ofNat (n m) j∈S := by
    induction j with
    | zero => simpa
    | succ j ih =>
      obtain ⟨i,w,t⟩ := g _ ih
      have v : Fin.ofNat (n m) j+1=Fin.ofNat (n m) (j+1) := Fin.ofNat_add j (1:H m)
      rw [←v,←sub_sub,←t,add_sub_cancel_right]
      exact w
  refine (card_lt_iff_ne_univ S).mp (by simpa [H,Height,n] using h) ?_
  apply eq_univ_of_forall
  intro b
  simpa using every (a-b).val

theorem edges_card (S : Finset (H m)) : (edges S).card=S.card :=
  card_image_of_injective _ (fun _ _ k => (Prod.mk.inj k).1)

theorem edges_simple (S : Finset (H m)) : simple (edges S) := by
  intro e h
  obtain ⟨i,g,rfl⟩ := mem_image.mp h
  refine ⟨(apart _).symm,?_⟩
  intro k
  obtain ⟨j,l,b⟩ := mem_image.mp k
  have t := Prod.mk.inj (show (j,j+1)=(i+1,i) from b)
  exact Switch.two i (by rw [←t.1];exact t.2)

theorem edges_free (a : x∉S) (b : ∀ i∈S, i+1≠x) : free (edges S) x := by
  intro e h
  obtain ⟨i,g,rfl⟩ := mem_image.mp h
  exact not_or.mpr ⟨fun q => a (q ▸ g),b _ g⟩

theorem edges_degree (a : x∉S) :
    degree (edges S) (x+1)=if x+1∈S then 1 else 0 := by
  have e : (edges S).filter (fun e => meets e (x+1)) =
      if x+1∈S then {arc (x+1)} else ∅ := by
    ext t
    rw [mem_filter]
    constructor
    · rintro ⟨g,v⟩
      obtain ⟨i,u,rfl⟩ := mem_image.mp g
      rcases (show i=x+1 ∨ i+1=x+1 from v) with rfl|v
      · simp [u]
      exact (a (add_right_cancel v ▸ u)).elim
    split
    · next u => rintro g;rw [mem_singleton.mp g];exact ⟨mem_image.mpr ⟨_,u,rfl⟩,Or.inl rfl⟩
    simp
  rw [degree,e]
  split <;> simp

theorem insert_run (a : x∉S) (b : ∀ i∈S, i+1≠x) :
    (runs (insert x S)).card=(runs S).card+(if x+1∈S then 1 else 0) := by
  have e : runs (insert x S) = if x+1∈S then insert x (runs S) else runs S := by
    ext i
    by_cases k : i=x
    · subst i;split <;> simp_all [runs]
    by_cases l : i∈S
    · split <;> simp [runs,l,k,b i l]
    split <;> simp [runs,k,l]
  have d : x∉runs S := fun v => a (mem_filter.mp v).1
  rw [e]
  split <;> simp [d]

theorem peel (a : x∉S) (b : ∀ i∈S, i+1≠x) :
    ((M m:ℝ)-S.card)*weight (edges (insert x S))=
      (if x+1∈S then (1:ℝ) else 2)*weight (edges S) := by
  have h := leaf (edges_simple S) (edges_free a b) (apart x)
  rw [edges_card,edges_degree a] at h
  rw [show edges (insert x S)=insert (x,x+1) (edges S) by rw [edges,image_insert];rfl,h]
  split <;> norm_num

theorem exact_probability (S : Finset (H m)) (h : S.card<n m) :
    ((M m).descFactorial S.card:ℝ)*weight (edges S)=
      2^S.card * (1/2:ℝ)^(runs S).card := by
  rcases S.eq_empty_or_nonempty with rfl|e
  · rw [show edges (m:=m) ∅=∅ by simp [edges],no_edges];simp [runs]
  obtain ⟨x,v,g⟩ := pick e h
  let T := S.erase x
  have d : T.card<S.card := card_erase_lt_of_mem v
  have a : x∉T := notMem_erase _ _
  have b : ∀ i∈T, i+1≠x := fun i u => g _ (mem_of_mem_erase u)
  have r := exact_probability T (d.trans h)
  have t : T.card≤M m := by unfold M;unfold n at h;omega
  rw [←show insert x T=S from insert_erase v,card_insert_of_notMem a,insert_run a b,
    Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub t,mul_right_comm,peel a b,
    mul_assoc,mul_comm (weight _),r,pow_succ,pow_add]
  split <;> ring
termination_by S.card

end
end PetalProbability.Dinner
