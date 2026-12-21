import ChanceCycle

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open Filter Asymptotics
variable {A B E : P m → Prop}

theorem exceptions (h : ∀ p, ¬E p → (A p ↔ B p)) : |Pr A-Pr B| ≤ Pr E := by
  rw [Pr,Pr,Pr,mean,mean,mean,←sub]
  refine (abs_avg ..).trans (mono ?_)
  intro p _
  by_cases t : E p
  · rw [yes t,abs_le]
    constructor <;> linarith [nn (A p),nn (B p),small (A p),small (B p)]
  rw [no t,propext (h _ t),sub_self,abs_zero]

theorem exceptional (h : 10≤m) : Pr (m:=m) (fun p => stray p ∨ overlap p) ≤ 992/N m :=
  (orPr ..).trans ((add_le_add (stray_bound h) (overlap_bound h)).trans_eq (by ring))

theorem locked_bound (h : 10≤m) :
    |Events.locked m-Real.exp (-3)| ≤ (K+416)/N m := by
  rw [locked_prob]
  have t := (exceptions (m:=m) (E:=stray) (fun p => compare_none (p:=p))).trans (stray_bound h)
  exact (abs_sub_le _ _ _).trans ((add_le_add t (no_short h)).trans_eq (by ring))

theorem few_bound (h : 10≤m) :
    |Events.few m-2*Real.exp (-3)| ≤ (K+992)/N m := by
  rw [few_prob]
  have t := (exceptions (m:=m) (E:=fun p => stray p ∨ overlap p)
    (fun p e => compare_cover (p:=p) (mt Or.inl e) (mt Or.inr e))).trans (exceptional h)
  exact (abs_sub_le _ _ _).trans ((add_le_add t (at_most_one h)).trans_eq (by ring))

def decays (f : ℕ → ℝ) (x : ℝ) :=
  (fun m => f m-x) =O[atTop] (fun m => (N m)⁻¹)

theorem asymptotic {f : ℕ → ℝ} {x c : ℝ}
    (a : ∀ᶠ m in atTop, |f m-x| ≤ c/N m) : decays f x := by
  refine isBigO_iff.mpr ⟨c,a.mono ?_⟩
  intro m e
  have t : 0<N m := by unfold N;positivity
  simpa only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr t),div_eq_mul_inv] using e

theorem theorem51_C : decays Events.locked (Real.exp (-3)) :=
  asymptotic ((eventually_ge_atTop 10).mono fun _ h => locked_bound h)

theorem denominator (m : ℕ) (h : 2≤m) :
    |Events.stable m - Real.exp (-2)| ≤ 3/N m := (Events.finite h).2.2.2

theorem positive : ∀ᶠ m in atTop, Real.exp (-2)/2 ≤ Events.stable m := by
  have t := Real.exp_pos (-2)
  obtain ⟨n,u⟩ := exists_nat_gt (6/Real.exp (-2))
  refine (eventually_ge_atTop (max n 2)).mono ?_
  intro m b
  obtain ⟨s,k⟩ := max_le_iff.mp b
  have a : 6/Real.exp (-2) ≤ N m := by
    unfold N
    have v : (n:ℝ)≤m := by exact_mod_cast s
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have r : 3/N m ≤ Real.exp (-2)/2 := by
    rw [div_le_iff₀ (by unfold N;positivity : 0<N m)]
    linarith [(div_le_iff₀ t).mp a]
  linarith [(abs_le.mp (denominator m k)).1]

def conditional (m : ℕ) :=
  Events.prob (m:=m) (fun p => Events.D p ∧ Events.H p) / Events.prob (m:=m) Events.D

theorem cover_limit : decays conditional (2/Real.exp 1) := by
  let y := 2/Real.exp 1
  have v : 0<y := by unfold y;positivity
  have t := Real.exp_pos (-2)
  have eq : y*Real.exp (-2)=2*Real.exp (-3) := by
    unfold y
    rw [div_eq_mul_inv,←Real.exp_neg,mul_assoc,←Real.exp_add]
    norm_num
  refine asymptotic (c:=(K+992+y*3)/(Real.exp (-2)/2))
    ((positive.and (eventually_ge_atTop 10)).mono ?_)
  rintro m ⟨a,k⟩
  have z : 0<Events.stable m := by linarith
  have g := mul_le_mul_of_nonneg_left (denominator m (by omega)) v.le
  rw [←abs_of_pos v,←abs_mul,mul_sub,eq,abs_sub_comm,abs_of_pos v] at g
  have b := (abs_sub_le _ _ _).trans (add_le_add (few_bound k) g)
  change |conditional m-y| ≤ _
  rw [conditional,Events.condition,div_sub' z.ne',mul_comm (Events.stable m),abs_div,abs_of_pos z,div_right_comm]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) a).trans ?_
  exact div_le_div_of_nonneg_right (b.trans_eq (by ring)) (by positivity)

theorem decays.limit {f : ℕ → ℝ} {x : ℝ} (e : decays f x) :
    Tendsto f atTop (nhds x) := by
  obtain ⟨c,u⟩ := isBigO_iff.mp e
  obtain ⟨i,b⟩ := eventually_atTop.mp u
  rw [Metric.tendsto_atTop]
  intro ε h
  obtain ⟨j,l⟩ := exists_nat_gt (c/ε)
  refine ⟨max i j,?_⟩
  intro m v
  obtain ⟨s,t⟩ := max_le_iff.mp v
  have z : 0<N m := by unfold N;positivity
  have w := b m s
  simp only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr z),←div_eq_mul_inv] at w
  rw [Real.dist_eq]
  refine w.trans_lt ((div_lt_iff₀ z).mpr ?_)
  have a : c/ε<N m := by
    unfold N
    have y : (j:ℝ)≤m := by exact_mod_cast t
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [mul_comm]
  exact (div_lt_iff₀ h).mp a

/-- Both limiting probabilities in the abstract, in the uniform
cyclic model. The second event quantifies over every bounded path. -/
theorem abstract_limits :
    Tendsto Events.locked atTop (nhds (Real.exp (-3))) ∧
    Tendsto Events.stable atTop (nhds (Real.exp (-2))) ∧
    Tendsto conditional atTop (nhds (2/Real.exp 1)) :=
  ⟨theorem51_C.limit,
    (asymptotic ((eventually_ge_atTop 2).mono fun m h => denominator m h)).limit,
    cover_limit.limit⟩

end
end PetalProbability.Chance
