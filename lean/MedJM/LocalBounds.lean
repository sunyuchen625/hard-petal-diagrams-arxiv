import LocalMany

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

theorem dirt_many (h : 20≤m) (g : Free s S) (d : S.card≤17) (e : T.card≤17) :
    avg s (fun p => bit (dirt S T p)) ≤ 816/N m := by
  have z : 0<N m := by linarith [big (show 10≤m by omega)]
  have v (a : Flag m) (f : Disjoint (supp a) S) :
      avg s (fun p => bit (brush a T p)) ≤ 408/(N m)^2 := by
    have u := union_bound (u:=s) (A:=brush a T) (supp a ×ˢ T)
      (fun p t => p t.1=t.2 ∧ event a p)
      (fun p _ ⟨x,k,y,l,t⟩ => ⟨(x,y),mem_product.mpr ⟨k,l⟩,t⟩)
      (fun i k => seen_many h g d _ (disjoint_left.mp f (mem_product.mp k).1) a f i.2)
    refine u.trans ?_
    rw [card_product]
    have b : (((supp a).card*T.card:ℕ):ℝ) ≤ 51 := by
      exact_mod_cast Nat.mul_le_mul (supp_card a) e
    field_simp
    linarith
  have u := union_bound (u:=s) (A:=dirt S T) (univ.filter fun a => Disjoint (supp a) S)
    (fun p a => brush a T p) (fun p _ ⟨a,f,k⟩ => ⟨a,mem_filter.mpr ⟨mem_univ _,f⟩,k⟩)
    (fun a k => v a (mem_filter.mp k).2)
  refine u.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..))
    (by positivity)).trans_eq ?_)
  rw [card_univ,Fintype.card_prod,Nat.cast_mul,Fintype.card_bool,size]
  push_cast
  field_simp
  ring

theorem compatible (h : 20≤m) (d : S.card≤17) {F : P m → ℝ}
    (l : Bdd F) (f : Far S F) (u v : P m) :
    |avg (pool S u) F-avg (pool S v) F| ≤ 3264/N m := by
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
  rw [shift,←Chance.sub]
  refine ((abs_avg ..).trans (mono w)).trans ?_
  rw [mul,Chance.add,←shift (fun p => bit (dirt S (S.image u) p))]
  have z (p q : P m) := dirt_many h (pool_free S p) d
    ((card_image_le (f:=q) (s:=S)).trans d)
  exact (mul_le_mul_of_nonneg_left (add_le_add (z u v) (z v u)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

theorem distant {F : P m → ℝ} (h : 20≤m) (d : S.card≤17) (l : Bdd F) (f : Far S F) (p : P m) :
    |avg (pool S p) F-mean F| ≤ 3264/N m := by
  let v := avg (pool S p) F
  have e : avg univ (fun q => v-avg (pool S q) F)=v-mean F := by
    rw [Chance.sub,const univ_nonempty,←pooling S F]
    rfl
  change |v-mean F| ≤ _
  rw [←e]
  have : 0<N m := by linarith [big (show 10≤m by omega)]
  exact (abs_avg ..).trans (le_const (by positivity) fun q _ => compatible h d l f p q)


end
end PetalProbability.Local
