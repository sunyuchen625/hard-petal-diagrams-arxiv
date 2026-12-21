import ChanceBounds

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {S : Finset (H m)} {p q : P m}

theorem extend (S : Finset (H m)) (p q : P m) :
    ∃ r : P m, (∀ i ∈ S, r (p i)=q i) ∧
      ∀ y, y ∉ S.image p → y ∉ S.image q → r y=y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert x S h ih =>
    obtain ⟨r,f,t⟩ := ih
    refine ⟨r.trans (Equiv.swap (r (p x)) (q x)),?_,?_⟩
    · intro i a
      rw [Equiv.trans_apply]
      rcases mem_insert.mp a with rfl|v
      · exact Equiv.swap_apply_left _ _
      rw [Equiv.swap_apply_of_ne_of_ne]
      · exact f i v
      · exact fun k => h ((p.injective (r.injective k)) ▸ v)
      rw [f i v]
      exact fun k => h ((q.injective k) ▸ v)
    · intro y a b
      simp only [image_insert,mem_insert,not_or] at a b
      have v := t y a.2 b.2
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (r.injective.ne a.1) (show r y≠q x by rw [v];exact b.1),v]

theorem move (S : Finset (H m)) (p q : P m) :
    ∃ e : Equiv.Perm (P m), (∀ w, w∈pool S p ↔ e w∈pool S q) ∧
      ∀ w∈pool S p, ∀ i∉S, w i≠e w i →
        w i∈S.image q ∧ e w i∈S.image p := by
  obtain ⟨r,h,t⟩ := extend S p q
  let e : Equiv.Perm (P m) := Equiv.equivCongr (Equiv.refl _) r
  have act (w : P m) (i) : e w i=r (w i) := rfl
  have b (w : P m) : w∈pool S p ↔ e w∈pool S q := by
    rw [inside,inside]
    constructor
    · exact fun j i a => (act w i).trans ((congrArg r (j i a)).trans (h i a))
    exact fun j i a => r.injective ((j i a).trans (h i a).symm)
  refine ⟨e,b,?_⟩
  intro w v i k g
  have ex {u l : P m} (f : u∈pool S l) : u i∉S.image l := by
    intro a
    obtain ⟨j,z,y⟩ := mem_image.mp a
    exact k ((u.injective ((inside.mp f j z).trans y)) ▸ z)
  constructor
  · by_contra a;exact g (t _ (ex v) a).symm
  by_contra a
  apply g
  apply r.injective
  exact (t _ a (ex ((b w).mp v))).symm

def Far (S : Finset (H m)) (F : P m → ℝ) : Prop :=
  ∀ ⦃p q⦄, (∀ i, Disjoint (supp i) S → (event i p ↔ event i q)) → F p=F q

def Bdd (F : P m → ℝ) := ∀ p, |F p|≤1

theorem agreement (h : 10≤m) (d : S.card≤3) {F : P m → ℝ}
    (l : Bdd F) (f : Far S F) (u v : P m) :
    |avg (pool S u) F-avg (pool S v) F| ≤ 576/N m := by
  obtain ⟨e,g,k⟩ := move S u v
  have shift (A : P m → ℝ) : avg (pool S v) A=avg (pool S u) (fun p => A (e p)) := by
    unfold avg
    rw [sum_equiv e g (fun _ _ => rfl : ∀ p ∈ pool S u, A (e p)=A (e p)),card_equiv e g]
  have w (p) (r : p∈pool S u) :
      |F p-F (e p)| ≤ 2*(bit (dirt S (S.image v) p)+bit (dirt S (S.image u) (e p))) := by
    have z := (abs_sub _ _).trans (add_le_add (l p) (l (e p)))
    by_cases a : dirt S (S.image v) p
    · rw [yes a];linarith [nn (dirt S (S.image u) (e p))]
    by_cases b : dirt S (S.image u) (e p)
    · rw [yes b];linarith [nn (dirt S (S.image v) p)]
    have eq : F p=F (e p) := by
      apply f
      intro i m
      by_cases t : ∀ j ∈ supp i, p j=e p j
      · exact iff_of_eq (ext_event i t)
      push Not at t
      obtain ⟨j,o,y⟩ := t
      obtain ⟨s,z⟩ := k _ r j (disjoint_left.mp m o) y
      exact ⟨fun w => (a ⟨i,m,j,o,_,s,rfl,w⟩).elim,fun w => (b ⟨i,m,j,o,_,z,rfl,w⟩).elim⟩
    rw [eq,sub_self,abs_zero,no a,no b];norm_num
  rw [shift,←sub]
  refine ((abs_avg ..).trans (mono w)).trans ?_
  rw [mul,add,←shift (fun p => bit (dirt S (S.image u) p))]
  have z (p q : P m) := dirt_bound h (pool_free S p) d
    ((card_image_le (f:=q) (s:=S)).trans d)
  exact (mul_le_mul_of_nonneg_left (add_le_add (z u v) (z v u)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end
end PetalProbability.Chance
