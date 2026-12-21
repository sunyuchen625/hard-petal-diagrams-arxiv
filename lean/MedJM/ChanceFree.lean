import ChanceMean

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev Panel (m : ℕ) := Finset (P m)
def Reads (S : Finset (H m)) {α : Type} (f : P m → α) : Prop :=
  ∀ ⦃p q⦄, (∀ i ∈ S, p i=q i) → f p=f q

def pool (S : Finset (H m)) (p : P m) :=
  univ.filter fun q : P m => ∀ i ∈ S, q i=p i
def Free (s : Panel m) (S : Finset (H m)) :=
  Reads S (fun p => p∈s)

variable {s : Panel m} {S T : Finset (H m)} {x y z : H m}
  {A : P m → Prop} {p q : P m}

theorem inside : p∈pool S q ↔ ∀ i ∈ S, p i=q i := by simp [pool]
theorem full (S : Finset (H m)) : Free univ S := fun _ _ _ => by simp
theorem pool_free (S : Finset (H m)) (p : P m) : Free (pool S p) S := by
  intro q r eq
  dsimp only
  rw [inside,inside]
  exact propext ⟨fun h i a => (eq i a).symm.trans (h i a),
    fun h i a => (eq i a).trans (h i a)⟩

theorem self (S : Finset (H m)) (p : P m) : (pool S p).Nonempty :=
  ⟨p,inside.mpr fun _ _ => rfl⟩

theorem Reads.subset {α : Type} {f : P m → α} (r : Reads S f) (h : S ⊆ T) :
    Reads T f := fun _ _ a => r (fun i b => a i (h b))

theorem Free.keep (g : Free s S) (r : Reads T A) : Free (s.filter A) (S∪T) := by
  intro p q h
  dsimp only
  rw [mem_filter,mem_filter,show (p ∈ s)=(q ∈ s) from g (fun i a => h i (mem_union_left _ a)),
    r (p:=p) (q:=q) (fun i a => h i (mem_union_right _ a))]

theorem Free.pin (g : Free s S) (y z : H m) :
    Free (s.filter fun p => p y=z) (insert y S) := by
  intro p q h
  dsimp only
  rw [mem_filter,mem_filter,show (p ∈ s)=(q ∈ s) from g (fun i a => h i (mem_insert_of_mem a)),h y (by simp)]

/-- A sum over all images of one free label can be replaced by the
sum over one distinguished image times the number of free labels. -/
theorem expose (g : Free s S) (a : x ∉ S) (F : P m → H m → ℝ)
    (r : ∀ p q : P m, (∀ i ∈ S, p i=q i) → F p=F q) :
    ((N m-S.card)*avg s (fun p => F p (p x))) =
    avg s (fun p => ∑ i ∈ Sᶜ, F p (p i)) := by
  have k : ((Sᶜ.card:ℕ):ℝ)=N m-S.card := by
    rw [card_compl,Nat.cast_sub (card_le_univ _),size]
  rw [sums]
  have l (i) (b : i∈Sᶜ) :
      avg s (fun p => F p (p i))=avg s (fun p => F p (p x)) := by
    let e := Switch.exchange x i
    have h (p : P m) (j) (z : j ∈ S) : p j=e p j := by
      change p j=p (Equiv.swap x i j)
      rw [Equiv.swap_apply_of_ne_of_ne (show j≠x by rintro rfl;exact a z)
        (show j≠i by rintro rfl;exact mem_compl.mp b z)]
    unfold avg
    congr 1
    apply sum_equiv e
    · intro p;exact iff_of_eq (g (h p))
    intro p _
    rw [←r p _ (h p)]
    change F p (p i)=F p (p (Equiv.swap x i x))
    rw [Equiv.swap_apply_left]
  rw [sum_congr rfl l,sum_const,nsmul_eq_mul,k]

theorem expose_le (h : 10≤m) (g : Free s S) (d : S.card≤10) (a : x ∉ S)
    (F : P m → H m → Prop) (r : Reads S F)
    (b : ℝ) (u : 0≤b) (k : ∀ p ∈ s, ∑ i ∈ Sᶜ, bit (F p (p i)) ≤ b) :
    avg s (fun p => bit (F p (p x))) ≤ 2*b/N m := by
  have t := big h
  have j : (S.card:ℝ)≤10 := by exact_mod_cast d
  have e := (expose g a (fun p i => bit (F p i))
    (fun _ _ eq => by rw [r eq])).trans_le (le_const u k)
  have v := lower (s:=s) (f:=fun p => bit (F p (p x))) (fun _ _ => nn _)
  rw [le_div_iff₀ (by linarith : 0<N m)]
  nlinarith

end
end PetalProbability.Chance
