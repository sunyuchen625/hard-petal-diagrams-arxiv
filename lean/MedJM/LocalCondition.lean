import LocalFibres

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

theorem uniform (h : 20≤m) (d : S.card≤8) (v : Solid S) (p q : P m) :
    |level S p-level S q| ≤ 1680000/(N m)^2 := by
  let T := S.image p ∪ S.image q
  have b (p : P m) : (S.image p).card≤8 := card_image_le.trans d
  have r : T.card≤17 := (card_union_le ..).trans (by have := b p;have := b q;omega)
  have g (p : P m) (a : S.image p⊆T) := base_error h ((b p).trans (by omega)) r a
    (pool_free (S.image p) p.symm) (fun _ l => dense v l)
  have y := g p subset_union_left
  rw [far_compare p q subset_union_left (b:=show S.image q⊆T from subset_union_right)] at y
  exact (abs_sub_le _ _ _).trans ((add_le_add y ((abs_sub_comm ..).trans_le
    (g q subset_union_right))).trans_eq (by ring))

def mild (S : Finset (H m)) (s : Panel m) :=
  avg s (block S)≤5000/N m ∧ avg s (collision S)≤100000/(N m)^2
def ref (S : Finset (H m)) := level S (Equiv.refl _)

theorem response (h : 20≤m) (d : S.card≤8) (v : Solid S) (f : Free s S)
    (u : s.Nonempty) (y : mild S s) :
    |avg s score-ref S| ≤ 23000000/(N m)^2 := by
  have t := pos m
  rw [←average f,←const u (ref S),←Chance.sub]
  have k (p) (_ : p∈s) :
      |avg (pool S p) score-ref S| ≤ 4100/N m*block S p+collision S p+1680000/(N m)^2 :=
    (abs_sub_le ..).trans (add_le_add (within_pool h d p) (uniform h d v p _))
  refine (abs_avg ..).trans ((mono k).trans ?_)
  rw [Chance.add,Chance.add,mul,const u]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left y.1 (by positivity)) y.2)
    (le_refl _)).trans ?_
  field_simp
  norm_num

theorem few_fixed (S : Finset (H m)) : (fixed S).card≤S.card :=
  card_le_card (fun _ h => (fixed_both.mp h).1)

theorem mild_full (h : 20≤m) (d : S.card≤8) : mild S univ := by
  have t := pos m
  have b : ((fixed S).card:ℝ)≤8 := by exact_mod_cast (few_fixed S).trans d
  constructor
  · refine (upper (u:=univ) (t:=fixed S) (F:=fun p i => edge i p)
      (fun i _ => marginal (by omega) (U i))).trans ?_
    field_simp;linarith
  refine (second (u:=univ) (t:=fixed S) (F:=fun p i => edge i p) (v:=16/(N m)^2)
    (by positivity) (fun i _ j _ k => joint (a:=U i) (b:=U j) (by omega) (fun e => k (congrArg Prod.snd e)))).trans ?_
  field_simp
  nlinarith [pow_le_pow_left₀ (by positivity) b 2]

def rate (s : Panel m) := avg s (fun p => bit (clear p))

theorem comparison (h : 20≤m) (d : S.card≤8) (v : Solid S)
    (f : Free s S) (u : s.Nonempty) (y : mild S s) (k : avg s w=mean (m:=m) w) :
    |rate s-Events.avoid m| ≤ 46000000/(N m)^2 := by
  have z := response h d v f u y
  have e := response h d v (full S) univ_nonempty (mild_full h d)
  have a := (abs_sub_le _ _ _).trans (add_le_add z ((abs_sub_comm ..).trans_le e))
  unfold score at a
  rw [Chance.add,Chance.add,mul,mul,k,mean,add_sub_add_right_eq_sub] at a
  rw [←avoid]
  exact a.trans_eq (by ring)

end
end PetalProbability.Local
