import SeriesDistance

namespace PetalProbability.Series
open Finset Chance Local Marks
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

theorem mark_order (h : 20≤m) (x : H m) :
    |Pr (mark x)-1/(N m)^2| ≤ 24/(N m)^3 := by
  have z := big (show 10≤m by omega)
  have t := pos m
  have u := Marks.positive h 2 (by norm_num)
  have v := Marks.positive h 4 (by norm_num)
  rw [mark_prob h,abs_le]
  constructor <;> field_simp <;> nlinarith [mul_nonneg
    (show 0≤N m-25 by linarith) t.le]

theorem common {A B : P m → Prop} (f : Free (on A) S) (g : Reads T B) :
    Free (on (fun p => A p ∧ B p)) (S∪T) := by
  have e : on (fun p => A p ∧ B p)=(on A).filter B := by ext;simp [on]
  rw [e];exact f.keep g

theorem bounds {k : ℕ} {A : P m → Prop} {G : Pattern m} (h : 20≤m)
    (t : Specifies A G k) (a : k≤10) :
    Pr A ≤ 4^k/(N m)^k := (t.cost h a).trans_eq (div_pow ..)

theorem distant_pair (h : 20≤m) (r : far x y) :
    |Pr (fun p => mark x p ∧ mark y p)-1/(N m)^4|≤8100/(N m)^5 := by
  let z := y▹3
  let a := y▹1
  let b := y▹5
  let u := y▹2
  let v := y▹4
  have t := shape h y
  have k : (window x).card=5 := (shape h x).count
  have d := unrelated r
  have i : a∉window x := disjoint_right.mp d (by simp [window,five,a])
  have j : b∉window x := disjoint_right.mp d (by simp [window,five,b])
  have l : u∉window x := disjoint_right.mp d (by simp [window,five,u])
  have e : v∉window x := disjoint_right.mp d (by simp [window,five,v])
  have f : Free (on (mark x)) (insert z (window x)) := by
    rw [show on (mark x)=room x from (panel x).symm];exact grow (samples _) _
  have dx := card_insert_le z (window x)
  have w := next_error h (by omega) f (z:=z) (a:=a) (b:=b) (by simp)
    (by simp [a,z,t.za.symm,i]) (by simp [b,z,t.zb.symm,j]) t.ab
    (bounds h (specifies x) (by decide)) (mark_order h x)
  have s₁ : Specifies (fun p => mark x p ∧ pair z a b p)
      (insert (a,4) (core x)) 3 := by
    have g : (a,4)∉core x := by
      simp [core];intro c;exact i (by rw [c];simp [window,five])
    refine ((specifies x).extra g (by norm_num [short])).pull (fun p u => ⟨u.1,?_⟩)
    change near (p (y▹1)) (p (y▹1▹4))
    rw [span];exact pair_near u.2
  have f' := common f (reads_pair z a b)
  have j₁ : (insert z (window x)∪{z,a,b}).card≤12 :=
    (card_union_le ..).trans (by have s : ({z,a,b}:Finset (H m)).card≤3 := card_le_three;omega)
  have p₁ : u∉insert z (window x)∪{z,a,b} := by
    simp only [mem_union,mem_insert,mem_singleton,l,or_false];exact by
      simp [u,z,a,b,t.zu.symm,t.au.symm,t.bu.symm]
  have p₂ : v∉insert z (window x)∪{z,a,b} := by
    simp only [mem_union,mem_insert,mem_singleton,e,or_false];exact by
      simp [v,z,a,b,t.zv.symm,t.av.symm,t.bv.symm]
  have g := next_error h j₁ f' (z:=z) (by simp) p₁ p₂ t.uv
    (bounds h s₁ (by decide)) w
  have q : (fun p => mark x p ∧ mark y p)=
      (fun p => (mark x p ∧ pair z a b p) ∧ pair z u v p) := by
    funext p;exact propext and_assoc.symm
  rw [q]
  have t := pos m
  exact g.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem distant_clear (h : 20≤m) (r : far x y) :
    |jointClear (fun p => mark x p ∧ mark y p)-c/(N m)^4|≤1100000/(N m)^5 := by
  have b : (window x∪window y).card≤17 := (card_union_le ..).trans (by
    have : (window x).card=5 := (shape h x).count
    have : (window y).card=5 := (shape h y).count
    omega)
  have e := joint_cost h ((specifies x).and (specifies y) (distinct (far_ne r)))
    (by decide) (rooms x y) b (fun i => by
      rw [mem_union];exact not_or.mpr ⟨unit_free i _,unit_free i _⟩)
  have w := multiply c_range.1.le (distant_pair h r)
  rw [mul_sub,←mul_div_assoc,mul_one] at w
  have := pos m
  refine (tri e w).trans ?_
  unfold scale
  norm_num
  field_simp
  linarith [c_range.2]

theorem marked_clear (h : 20≤m) (x : H m) :
    |jointClear (mark x)-Events.avoid m/((N m-2)*(N m-4))|≤736000000/(N m)^4 := by
  have u := multiply (prob_nn (mark x)) (cancellation h x)
  rw [mul_sub,Local.rate,panel,←Marks.joint,mark_prob h,one_div,inv_mul_eq_div] at u
  have t := pos m
  refine u.trans ?_
  have b := bounds h (specifies x) (by decide)
  rw [mark_prob h,one_div] at b
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

end
end PetalProbability.Series
