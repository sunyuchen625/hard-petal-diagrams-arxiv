import FiniteEstimates

/-! The matching calculation in S4. We keep the set of unused
heights arbitrary, so that removing an edge never needs reindexing. -/
namespace PetalProbability.Match
open Finset
open scoped Classical
variable {α : Type} {F : Finset α} {R : Finset ℕ} {π : α → ℕ → ℕ}
variable {u v w : ℕ}

/-- Invariance of the uniform finite experiment under relabelling
the free heights, without any separation condition on the sample. -/
structure Uniform (F : Finset α) (π : α → ℕ → ℕ) (R : Finset ℕ) : Prop where
  inside : ∀ p ∈ F, ∀ u ∈ R, π p u ∈ R
  diff : ∀ p ∈ F, ∀ u ∈ R, π p u ≠ u
  back : ∀ p ∈ F, ∀ u ∈ R, π p (π p u) = u
  swap : ∀ v ∈ R, ∀ w ∈ R, ∃ f : α → α, Function.Injective f ∧
    ∀ p ∈ F, f p ∈ F ∧ ∀ i ∈ R,
      π (f p) (Equiv.swap v w i) = Equiv.swap v w (π p i)

noncomputable def onEdge (F : Finset α) (π : α → ℕ → ℕ) (u v : ℕ) :=
  F.filter fun p => π p u=v

theorem Uniform.partner_le (h : Uniform F π R) (a : u ∈ R) (b : v ∈ R) (c : w ∈ R)
    (d : u≠v) (e : u≠w) : (onEdge F π u v).card ≤ (onEdge F π u w).card := by
  obtain ⟨f,inj,per⟩:=h.swap v b w c
  apply card_le_card_of_injOn f _ inj.injOn
  intro p hp
  obtain ⟨i,j⟩:=mem_filter.mp hp
  obtain ⟨s,t⟩:=per p i
  have k:=t u a
  rw [Equiv.swap_apply_of_ne_of_ne d e,j,Equiv.swap_apply_left] at k
  exact mem_filter.mpr ⟨s,k⟩

theorem Uniform.partner (h : Uniform F π R) (a : u ∈ R) (b : v ∈ R) (d : u≠v) :
    (R.card-1)*(onEdge F π u v).card = F.card := by
  have sum : ∑ w ∈ R.erase u, (onEdge F π u w).card = F.card := by
    symm
    apply card_eq_sum_card_fiberwise (f:=fun p => π p u)
    intro p hp
    exact mem_erase.mpr ⟨h.diff p hp u a,h.inside p hp u a⟩
  rw [← sum]
  calc
    _ = ∑ _ ∈ R.erase u, (onEdge F π u v).card := by
      simp only [sum_const,smul_eq_mul,card_erase_of_mem a]
    _ = _ := by
      apply sum_congr rfl
      intro w hw
      obtain ⟨e,c⟩:=mem_erase.mp hw
      exact le_antisymm (h.partner_le a b c d e.symm) (h.partner_le a c b e.symm d)

theorem Uniform.remove (h : Uniform F π R) (a : u ∈ R) (_b : v ∈ R) :
    Uniform (onEdge F π u v) π ((R.erase u).erase v) := by
  have key (p) (hp : p ∈ onEdge F π u v) (i) (hi : i ∈ (R.erase u).erase v) :
      π p i ∈ (R.erase u).erase v := by
    obtain ⟨k,l⟩:=mem_filter.mp hp
    obtain ⟨m,t⟩:=mem_erase.mp hi
    obtain ⟨n,g⟩:=mem_erase.mp t
    have s:=h.back p k i g
    have r:=h.back p k u a
    rw [l] at r
    exact mem_erase.mpr ⟨fun f => n (s.symm.trans ((congrArg (π p) f).trans r)),
      mem_erase.mpr ⟨fun f => m (s.symm.trans ((congrArg (π p) f).trans l)),h.inside p k i g⟩⟩
  have sub : (R.erase u).erase v ⊆ R :=
    Subset.trans (erase_subset _ _) (erase_subset _ _)
  refine ⟨key,fun p hp i hi => h.diff p (mem_filter.mp hp).1 i (sub hi),
    fun p hp i hi => h.back p (mem_filter.mp hp).1 i (sub hi),?_⟩
  intro x hx y hy
  obtain ⟨f,inj,per⟩:=h.swap x (sub hx) y (sub hy)
  refine ⟨f,inj,?_⟩
  intro p hp
  obtain ⟨s,t⟩:=mem_filter.mp hp
  obtain ⟨i,j⟩:=per p s
  refine ⟨mem_filter.mpr ⟨i,?_⟩,fun z hz => j z (sub hz)⟩
  simp only [mem_erase] at hx hy
  have k:=j u a
  rwa [Equiv.swap_apply_of_ne_of_ne hx.2.1.symm hy.2.1.symm,t,
    Equiv.swap_apply_of_ne_of_ne hx.1.symm hy.1.symm] at k

end PetalProbability.Match
#print axioms PetalProbability.Match.Uniform.partner
#print axioms PetalProbability.Match.Uniform.remove
