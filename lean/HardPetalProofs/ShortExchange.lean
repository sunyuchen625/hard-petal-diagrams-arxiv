import PetalumaBridge

/-! Exact probability of the short exchange witness, before imposing gap-freeness. -/
namespace PetalProbability
open Finset PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

/-- With heights shifted down by x, the basepoint is 2, and (0,4), (1,3)
are in its matching. Ordinary numerical gaps are read after this shift. -/
def shortAt (x : Height m) (p : Cycle m) : Prop :=
  ∃ b : Height m, (p b - x).val = 2 ∧ paired p b x 0 4 ∧ paired p b x 1 3

private def filled (q : Deal m) : Prop :=
  (q none).val = 2 ∧ Marked q 1

private def values : Slot m → Height m
  | none => ⟨2,by omega⟩
  | some (none, false) => ⟨0,by omega⟩
  | some (none, true) => ⟨4,by omega⟩
  | some (some none, false) => ⟨1,by omega⟩
  | some (some none, true) => ⟨3,by omega⟩
  | some (some (some i), d) => ⟨5+2*i.val+d.toNat,by cases d <;> simp <;> omega⟩

private def standard (m : ℕ) : Deal m :=
  Equiv.ofBijective values (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (_|⟨_|(_|i),a⟩) (_|⟨_|(_|j),b⟩) e
      all_goals try cases a
      all_goals try cases b
      all_goals
        simp only [values, Bool.toNat_false, Bool.toNat_true, Fin.mk.injEq] at e
        first | rfl | omega | simp [show i = j by omega]
    · simp [Height, Slot]; omega)

private def available (m : ℕ) := univ.map (freeSlot m)

private theorem fill_iff (q : Deal m) :
    filled q ↔ q.trans (standard m).symm ∈ permsOfFinset (available m) := by
  rw [mem_perms_of_finset_iff]
  have eq (x : Slot m) :
      (q.trans (standard m).symm) x = x ↔ (q x).val = (values x).val := by
    rw [Equiv.trans_apply, Equiv.symm_apply_eq, ← Fin.ext_iff]
    rfl
  constructor
  · rintro ⟨base,h⟩ (_|⟨_|(_|i),d⟩) he
    · exact (he ((eq _).mpr base)).elim
    · exfalso; apply he
      apply (eq _).mpr
      cases d
      · exact h.left
      · exact h.right
    · exfalso; apply he
      apply (eq _).mpr
      cases d
      · exact h.innerLeft
      · exact h.innerRight
    · exact mem_map.mpr ⟨(i,d),mem_univ _,rfl⟩
  · intro h
    have fix (x : Slot m) (hx : x ∉ available m) : (q x).val = (values x).val :=
      (eq _).mp (Classical.byContradiction fun he => hx (h he))
    constructor
    · exact fix none (by
        intro hx; obtain ⟨⟨i,d⟩,_,e⟩ := mem_map.mp hx; cases e)
    · constructor
      · exact fix (some (none,false)) (by
        intro hx; obtain ⟨⟨i,d⟩,_,e⟩ := mem_map.mp hx; cases e)
      · exact fix (some (none,true)) (by
        intro hx; obtain ⟨⟨i,d⟩,_,e⟩ := mem_map.mp hx; cases e)
      · exact fix (some (some none,false)) (by
        intro hx; obtain ⟨⟨i,d⟩,_,e⟩ := mem_map.mp hx; cases e)
      · exact fix (some (some none,true)) (by
        intro hx; obtain ⟨⟨i,d⟩,_,e⟩ := mem_map.mp hx; cases e)

private theorem filled_card (m : ℕ) :
    ((univ : Finset (Deal m)).filter filled).card = (2*m).factorial := by
  let e : Deal m ≃ Equiv.Perm (Slot m) :=
    Equiv.equivCongr (Equiv.refl _) (standard m).symm
  have hem : ((univ : Finset (Deal m)).filter filled).map e.toEmbedding =
      permsOfFinset (available m) := by
    ext f
    rw [mem_map]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (fill_iff q).mp (mem_filter.mp hq).2
    · intro h
      refine ⟨e.symm f, mem_filter.mpr ⟨mem_univ _,(fill_iff _).mpr ?_⟩,e.apply_symm_apply f⟩
      change e (e.symm f) ∈ _
      rwa [e.apply_symm_apply]
  rw [← card_map (f:=e.toEmbedding),hem,card_perms_of_finset]
  simp [available, Nat.mul_comm]

private theorem base_read (p : Cycle m) (b x : Height m) (o : Order m) :
    readAt b x o p none = p b - x := by
  change p (b + (0 : Height m)) - x = _
  rw [add_zero]

private theorem as_order (x : Height m) (p : Cycle m) :
    shortAt x p ↔ ∃ b o, filled (readAt b x o p) := by
  constructor
  · rintro ⟨b,base,⟨i,d,h₀,h₁⟩,⟨j,c,h₂,h₃⟩⟩
    have hne : j ≠ i := by
      rintro rfl
      cases c <;> cases d <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨b,(i,k,d,c),by rwa [base_read],?_⟩
    constructor
    · cases d <;> exact h₀
    · cases d <;> exact h₁
    · cases c <;> exact h₂
    · cases c <;> exact h₃
  · rintro ⟨b,⟨i,k,d,c⟩,base,h⟩
    rw [base_read] at base
    refine ⟨b,base,⟨i,d,?_,?_⟩,⟨i.succAbove k,c,?_,?_⟩⟩
    · cases d <;> exact h.left
    · cases d <;> exact h.right
    · cases c <;> exact h.innerLeft
    · cases c <;> exact h.innerRight

private theorem unique_read {p : Cycle m} {b b' x : Height m} {o o' : Order m}
    (h : filled (readAt b x o p)) (h' : filled (readAt b' x o' p)) :
    (b,o) = (b',o') := by
  have inj := (p.trans (Equiv.subRight x)).injective
  have hb : b = b' := by
    apply inj
    apply Fin.ext
    exact ((congrArg Fin.val (base_read p b x o)).symm.trans h.1).trans
      (((congrArg Fin.val (base_read p b' x o')).symm.trans h'.1).symm)
  subst b'
  rcases o with ⟨i,k,d,c⟩
  rcases o' with ⟨j,l,e,f⟩
  have hleft : (i,d)=(j,e) := by
    apply Option.some.inj
    apply (positions b).injective
    apply inj
    cases d <;> cases e <;> exact Fin.ext (h.2.left.trans h'.2.left.symm)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hleft
  have hright : (i.succAbove k,c)=(i.succAbove l,f) := by
    apply Option.some.inj
    apply (positions b).injective
    apply inj
    cases c <;> cases f <;> exact Fin.ext (h.2.innerLeft.trans h'.2.innerLeft.symm)
  obtain ⟨hl,rfl⟩ := Prod.mk.inj hright
  rw [Fin.succAbove_right_inj.mp hl]

private def placements (x : Height m) (k : Height m × Order m) : Finset (Cycle m) :=
  univ.filter fun p => filled (readAt k.1 x k.2 p)

private theorem placements_card (x : Height m) (k : Height m × Order m) :
    (placements x k).card = (2*m).factorial := by
  let e : Cycle m ≃ Deal m :=
    Equiv.equivCongr (layout k.1 k.2).symm (Equiv.subRight x)
  have h : (placements x k).map e.toEmbedding = univ.filter filled := by
    ext q
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    · intro h
      refine mem_map.mpr ⟨e.symm q, mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply q⟩
      change filled (e (e.symm q))
      rw [e.apply_symm_apply]
      exact (mem_filter.mp h).2
  rw [← card_map (f:=e.toEmbedding),h,filled_card]

theorem shortAt_card (x : Height m) :
    (univ.filter (shortAt x)).card =
      Fintype.card (Height m × Order m) * (2*m).factorial := by
  have cover : univ.filter (shortAt x) = univ.biUnion (placements x) := by
    ext p
    simp only [mem_filter,mem_univ,true_and,as_order,mem_biUnion,placements,Prod.exists]
  have disjoint : (↑(univ : Finset (Height m × Order m)) : Set _).PairwiseDisjoint (placements x) := by
    intro k _ l _ ne
    apply disjoint_left.mpr
    intro p hp hq
    exact ne (unique_read (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  rw [cover,card_biUnion disjoint]
  simp [placements_card]

/-- The singleton interior is occupied by the base, hence neither endpoint
of a remaining pair is in the interior. -/
theorem shortAt.hasExchange {x : Height m} {p : Cycle m} (h : shortAt x p) :
    hasExchange p := by
  obtain ⟨b,base,outer,inner⟩ := h
  refine ⟨b,x,0,3,by decide,by omega,outer,inner,?_⟩
  intro i
  have missing (d : Bool) : entry p b x i d ∉ Ico 2 3 := by
    intro hm
    rw [mem_Ico] at hm
    have h : entry p b x i d = 2 := by omega
    have he := (p.trans (Equiv.subRight x)).injective
    have same : positions b (some (i,d)) = positions b none := by
      apply he
      apply Fin.ext
      change entry p b x i d = (p (b + (0 : Height m)) - x).val
      rw [h,add_zero,base]
    cases (positions b).injective same
  exact iff_of_false (missing false) (missing true)

private theorem shortAt_shift (x : Height m) (p : Cycle m) (s : Height m) :
    shortAt x ((Equiv.addLeft s).trans p) ↔ shortAt x p := by
  have shift (b : Height m) (i : Fin (m+2)) (d : Bool) :
      entry ((Equiv.addLeft s).trans p) b x i d = entry p (s+b) x i d := by
    simp only [entry,positions_pair,Equiv.trans_apply,Equiv.coe_addLeft,add_assoc]
  simp only [shortAt,paired,shift,Equiv.trans_apply,Equiv.coe_addLeft]
  constructor
  · rintro ⟨b,h⟩; exact ⟨s+b,h⟩
  · rintro ⟨b,h⟩; exact ⟨-s+b,by simpa only [add_neg_cancel_left] using h⟩

/-- For a fixed height x, the short event has exactly this probability
on canonical cyclic words, including when x+4 crosses the height cut. -/
theorem cyclic_shortAt (x : Height m) :
    let N : ℝ := 2*m+5
    ((univ.filter fun p : CyclicCycle m => shortAt x p.val).card : ℝ) /
      (Fintype.card (CyclicCycle m) : ℝ) = 1/((N-2)*(N-4)) := by
  intro N
  rw [cyclic_prob_eq (shortAt x) (shortAt_shift x),shortAt_card]
  have hp : (0:ℝ) < (2*m).factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [Fintype.card_prod, Cycle, Fintype.card_perm, Height, Order, Fintype.card_bool,
    Fintype.card_fin, Nat.factorial_succ]
  dsimp [N]
  push_cast
  rw [show 2*(m:ℝ)+5-2=2*m+3 by ring, show 2*(m:ℝ)+5-4=2*m+1 by ring]
  field_simp
  ring

end
end PetalProbability
#print axioms PetalProbability.shortAt_card
#print axioms PetalProbability.shortAt.hasExchange
#print axioms PetalProbability.cyclic_shortAt
