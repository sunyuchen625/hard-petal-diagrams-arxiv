import SharpProbability
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Interval.Finset.Nat

namespace PetalProbability
open Finset
noncomputable section

/-- Slots after putting the two marked pairs first. The outermost `none` is the base. -/
abbrev Slot (m : ℕ) := Option (Option (Option (Fin m)) × Bool)
abbrev Height (m : ℕ) := Fin (2*m+5)
abbrev Deal (m : ℕ) := Slot m ≃ Height m

variable {m : ℕ}

def freeSlot (m : ℕ) : (Fin m × Bool) ↪ Slot m where
  toFun z := some (some (some z.1), z.2)
  inj' := by rintro ⟨i,b⟩ ⟨j,c⟩; simp

def occupied (p : Deal m) (a : ℕ) : Finset (Fin m × Bool) :=
  univ.filter fun z => (p (freeSlot m z)).val ∈ Ico 2 (a+2)

structure Marked (p : Deal m) (a : ℕ) : Prop where
  left : (p (some (none,false))).val = 0
  right : (p (some (none,true))).val = a+3
  innerLeft : (p (some (some none,false))).val = 1
  innerRight : (p (some (some none,true))).val = a+2

def separated (p : Deal m) : Prop :=
  ∀ i, (p (some (i,false))).val+1 ≠ (p (some (i,true))).val ∧
       (p (some (i,true))).val+1 ≠ (p (some (i,false))).val

theorem occupied_card {p : Deal m} {a : ℕ} (ha : a ≤ m) (h : Marked p a) :
    (occupied p a).card = if (p none).val ∈ Ico 2 (a+2) then a-1 else a := by
  have bound : (occupied p a).card = ((Ico 2 (a+2)).erase (p none).val).card := by
    apply card_bij (fun z _ => (p (freeSlot m z)).val)
    · intro z hz
      refine mem_erase.mpr ⟨?_, (mem_filter.mp hz).2⟩
      intro he
      have := p.injective (Fin.ext he)
      simp [freeSlot] at this
    · exact fun _ _ _ _ he => (freeSlot m).injective (p.injective (Fin.ext he))
    · intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have hI := mem_Ico.mp hj
      obtain ⟨z,hz⟩ := p.surjective (⟨j,by omega⟩ : Height m)
      have hv : (p z).val = j := congrArg Fin.val hz
      rcases z with _ | ⟨_ | (_ | i),b⟩
      · exact (hne hv.symm).elim
      · cases b <;> simp [h.left,h.right] at hv <;> omega
      · cases b <;> simp [h.innerLeft,h.innerRight] at hv <;> omega
      · exact ⟨(i,b),mem_filter.mpr ⟨mem_univ _,by rw [← hv] at hj; exact hj⟩,hv⟩
  rw [bound]
  split
  · next hx => simp [card_erase_of_mem hx]
  · next hx => simp [erase_eq_of_notMem hx]

/-- The even and odd interval sizes use disjoint sets of base heights. -/
def baseChoices (m t : ℕ) : Finset ℕ :=
  if t = 0 then {2} else Ico 2 (2*t+3) ∪ Ico (2*t+4) (2*m+5)

def intervalSize (t y : ℕ) : ℕ := if y ≤ 2*t+2 then 2*t+1 else 2*t

theorem baseChoices_card {t : ℕ} (ht : t ≤ m/2) :
    (baseChoices m t).card ≤ if t = 0 then 1 else 2*m+2 := by
  unfold baseChoices
  split
  · simp
  · refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ico,Nat.card_Ico]
    omega

theorem baseCases {p : Deal m} {a t : ℕ} (ha : a ≤ m) (h : Marked p a)
    (hs : separated p) (ht : (occupied p a).card = 2*t) :
    t ≤ m/2 ∧ (p none).val ∈ baseChoices m t ∧ a = intervalSize t (p none).val := by
  have diff (z : Option (Option (Fin m)) × Bool) : (p none).val ≠ (p (some z)).val :=
    fun he => by have := p.injective (Fin.ext he); contradiction
  have hl := diff (none,false)
  have hr := diff (none,true)
  have hil := diff (some none,false)
  have hir := diff (some none,true)
  have gap := (hs (some none)).1
  rw [h.left] at hl
  rw [h.right] at hr
  rw [h.innerLeft] at hil gap
  rw [h.innerRight] at hir gap
  simp only [occupied_card ha h,mem_Ico] at ht
  have par : (a=2*t ∧ 2*t+4 ≤ (p none).val) ∨
      (a=2*t+1 ∧ 2 ≤ (p none).val ∧ (p none).val ≤ 2*t+2) := by split at ht <;> omega
  refine ⟨by omega,?_,by unfold intervalSize; split <;> omega⟩
  unfold baseChoices
  split
  · rw [mem_singleton]
    omega
  · simp only [mem_union,mem_Ico]; omega

theorem onePair {p : Deal m} {a : ℕ} (ha : a ≤ m) (h : Marked p a)
    (hs : separated p) (hw : whole (occupied p a)) (hc : (occupied p a).card = 2) :
    a = 3 ∧ (p none).val = 3 ∧
    ∃ i d, (p (freeSlot m (i,d))).val = 2 ∧ (p (freeSlot m (i,!d))).val = 4 := by
  have diff (z : Option (Option (Fin m)) × Bool) : (p none).val ≠ (p (some z)).val :=
    fun he => by have := p.injective (Fin.ext he); contradiction
  obtain ⟨⟨i,b⟩,hi⟩ := card_pos.mp (show 0 < (occupied p a).card by omega)
  simp only [occupied_card ha h,mem_Ico] at hc
  have facts : a ≤ 3 ∧ (a=3 → 2 ≤ (p none).val ∧ (p none).val ≤ 4) := by
    split at hc <;> omega
  obtain ⟨h₀,h₁⟩ : (i,false) ∈ occupied p a ∧ (i,true) ∈ occupied p a := by
    cases b
    · exact ⟨hi,(hw i).mp hi⟩
    · exact ⟨(hw i).mpr hi,hi⟩
  have l := mem_Ico.mp (mem_filter.mp h₀).2
  have r := mem_Ico.mp (mem_filter.mp h₁).2
  have d : (p (some (some (some i),false))).val ≠ (p (some (some (some i),true))).val :=
    fun he => by have := p.injective (Fin.ext he); simp at this
  have pair := hs (some (some i))
  have nl := diff (some (some i),false)
  have nr := diff (some (some i),true)
  change 2 ≤ (p (some (some (some i),false))).val ∧
    (p (some (some (some i),false))).val < a+2 at l
  change 2 ≤ (p (some (some (some i),true))).val ∧
    (p (some (some (some i),true))).val < a+2 at r
  refine ⟨by omega,by omega,i,?_⟩
  by_cases hv : (p (some (some (some i),false))).val = 2
  · exact ⟨false,hv,show (p (some (some (some i),true))).val = 4 by omega⟩
  · exact ⟨true,show (p (some (some (some i),true))).val = 2 by omega,
      show (p (some (some (some i),false))).val = 4 by omega⟩

private theorem fibreBound {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : Finset (α ≃ β)) (S T : Finset α) (hd : Disjoint S T)
    (compat : ∀ p ∈ F, ∀ q ∈ F, ∀ i j, p i = q j →
       i = j ∨ (i ∈ S ∧ j ∈ S) ∨ (i ∈ T ∧ j ∈ T)) :
    F.card ≤ S.card.factorial * T.card.factorial := by
  rcases F.eq_empty_or_nonempty with he | ⟨q,hq⟩
  · simp [he]
  let e (p : F) : Equiv.Perm α := p.val.trans q.symm
  have split (p : F) (i : α) :
      i = e p i ∨ (i ∈ S ∧ e p i ∈ S) ∨ (i ∈ T ∧ e p i ∈ T) :=
    compat _ p.property q hq i _ (by simp [e])
  have hs (p : F) (i : α) : e p i ∈ S ↔ i ∈ S := by
    have ds := disjoint_left.mp hd
    rcases split p i with h|h|h
    · rw [← h]
    · exact iff_of_true h.2 h.1
    · exact iff_of_false (fun hi => ds hi h.2) (fun hi => ds hi h.1)
  have ht (p : F) (i : α) : e p i ∈ T ↔ i ∈ T := by
    have ds := disjoint_left.mp hd
    rcases split p i with h|h|h
    · rw [← h]
    · exact iff_of_false (ds h.2) (ds h.1)
    · exact iff_of_true h.2 h.1
  let code (p : F) : Equiv.Perm S × Equiv.Perm T :=
    ((e p).subtypePerm (p:=fun x => x ∈ S) (hs p), (e p).subtypePerm (p:=fun x => x ∈ T) (ht p))
  have inj : Function.Injective code := by
    intro p r h
    apply Subtype.ext
    ext i
    apply q.symm.injective
    change e p i = e r i
    by_cases hi : i ∈ S
    · exact congrArg (fun a : Equiv.Perm S × Equiv.Perm T => (a.1 ⟨i,hi⟩).val) h
    by_cases hj : i ∈ T
    · exact congrArg (fun a : Equiv.Perm S × Equiv.Perm T => (a.2 ⟨i,hj⟩).val) h
    have fixed (u : F) : i = e u i := (split u i).resolve_right (by simp [hi,hj])
    exact (fixed p).symm.trans (fixed r)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_perm] using
    Fintype.card_le_of_injective code inj

open scoped Classical
def assigned (m a y : ℕ) (s : Finset (Fin m × Bool)) : Finset (Deal m) :=
  univ.filter fun p => Marked p a ∧ (p none).val = y ∧ occupied p a = s

theorem assigned_card (a y : ℕ) (s : Finset (Fin m × Bool)) :
    (assigned m a y s).card ≤ s.card.factorial * (2*m-s.card).factorial := by
  let e := freeSlot m
  have disj : Disjoint (s.map e) (sᶜ.map e) := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    rw [mem_map',mem_compl] at hw
    exact hw hu
  have fixed {p q : Deal m} (hp : p ∈ assigned m a y s) (hq : q ∈ assigned m a y s)
      (i : Slot m) : (∃ z, e z = i) ∨ p i = q i := by
    obtain ⟨h,b,_⟩ := (mem_filter.mp hp).2
    obtain ⟨g,c,_⟩ := (mem_filter.mp hq).2
    rcases i with _|⟨_ | (_ | j),d⟩
    · exact Or.inr (Fin.ext (b.trans c.symm))
    · right; apply Fin.ext; cases d
      · exact h.left.trans g.left.symm
      · exact h.right.trans g.right.symm
    · right; apply Fin.ext; cases d
      · exact h.innerLeft.trans g.innerLeft.symm
      · exact h.innerRight.trans g.innerRight.symm
    · exact Or.inl ⟨(j,d),rfl⟩
  suffices (assigned m a y s).card ≤ (s.map e).card.factorial * (sᶜ.map e).card.factorial by
    simpa [card_compl,Nat.mul_comm] using this
  apply fibreBound _ _ _ disj
  intro p hp q hq i j hij
  rcases fixed hp hq i with ⟨u,rfl⟩ | hl
  · rcases fixed hp hq j with ⟨v,rfl⟩ | hr
    · have hu : u ∈ s ↔ (p (e u)).val ∈ Ico 2 (a+2) := by
        rw [← (mem_filter.mp hp).2.2.2]
        simp [occupied,e]
      have hv : v ∈ s ↔ (q (e v)).val ∈ Ico 2 (a+2) := by
        rw [← (mem_filter.mp hq).2.2.2]
        simp [occupied,e]
      rw [hij] at hu
      right
      simp only [mem_map',mem_compl,hu,hv]
      by_cases h : (q (e v)).val ∈ Ico 2 (a+2) <;> simp [h]
    · exact Or.inl (p.injective (hij.trans hr.symm))
  · exact Or.inl (q.injective (hl.symm.trans hij))

def wholeSets (m t : ℕ) : Finset (Finset (Fin m × Bool)) :=
  ((univ : Finset (Fin m × Bool)).powersetCard (2*t)).filter (fun s => decide (whole s))

def layer (m t : ℕ) : Finset (Deal m) :=
  (baseChoices m t).biUnion fun y =>
    (wholeSets m t).biUnion (assigned m (intervalSize t y) y)

theorem layer_card {t : ℕ} (ht : t ≤ m/2) :
    ((layer m t).card : ℝ) ≤ (if t = 0 then 1 else (2*(m:ℝ)+2)) *
      f m t * (2*m).factorial := by
  let u := (2*t).factorial * (2*m-2*t).factorial
  have bound : (layer m t).card ≤ (if t = 0 then 1 else 2*m+2) * (m.choose t * u) := by
    calc
      _ ≤ ∑ y ∈ baseChoices m t, ((wholeSets m t).biUnion (assigned m (intervalSize t y) y)).card :=
        card_biUnion_le
      _ ≤ ∑ _ ∈ baseChoices m t, ∑ _ ∈ wholeSets m t, u := by
        refine sum_le_sum fun y _ => card_biUnion_le.trans (sum_le_sum fun s hs => ?_)
        have se := (mem_powersetCard.mp (mem_filter.mp hs).1).2
        simpa [se,u] using assigned_card (intervalSize t y) y s
      _ ≤ _ := by
        have hc : (wholeSets m t).card = m.choose t := card_whole m t
        simp only [sum_const,smul_eq_mul,hc]
        exact Nat.mul_le_mul_right _ (baseChoices_card ht)
  have hchoose : 0 < ((2*m).choose (2*t) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2*t ≤ 2*m)
  have hc : ((2*m).choose (2*t) : ℝ) * u = ((2*m).factorial : ℝ) := by
    exact_mod_cast (show (2*m).choose (2*t) * u = (2*m).factorial from
      (mul_assoc _ _ _).symm.trans (Nat.choose_mul_factorial_mul_factorial (by omega)))
  apply le_trans (Nat.cast_le.mpr bound : ((layer m t).card : ℝ) ≤ _)
  rw [← hc, f]
  push_cast
  apply le_of_eq
  field_simp

def admissible (p : Deal m) : Prop :=
  separated p ∧ ∃ a ≤ m, Marked p a ∧ whole (occupied p a) ∧ (occupied p a).card ≠ 2

theorem admissible_mem {p : Deal m} (hp : admissible p) :
    p ∈ layer m 0 ∪ (range (m/2-1)).biUnion (fun j => layer m (j+2)) := by
  obtain ⟨hs,a,ha,h,hw,hn⟩ := hp
  let s := occupied p a
  let t := (s.image Prod.fst).card
  have ht : s.card = 2*t := by
    have he : liftPairs (s.image Prod.fst) = s := (whole_iff s).mp hw
    exact (congrArg Finset.card he).symm.trans (by simp [liftPairs,t,Nat.mul_comm])
  obtain ⟨le,hy,eq⟩ := baseCases ha h hs ht
  have atLayer : p ∈ layer m t := by
    refine mem_biUnion.mpr ⟨_,hy,mem_biUnion.mpr ⟨s,?_,?_⟩⟩
    · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ht⟩,decide_eq_true hw⟩
    · rw [← eq]
      exact mem_filter.mpr ⟨mem_univ _,h,rfl,rfl⟩
  apply mem_union.mpr
  by_cases hz : t = 0
  · exact Or.inl (hz ▸ atLayer)
  have nh : t ≠ 1 := fun e => hn (ht.trans (by rw [e]))
  exact Or.inr (mem_biUnion.mpr ⟨t-2,mem_range.mpr (by omega),by
    rw [show t-2+2=t by omega]; exact atLayer⟩)

theorem admissible_card (hm : 2 ≤ m) :
    (((univ : Finset (Deal m)).filter admissible).card : ℝ) ≤
      (1 + (2*(m:ℝ)+2)*(∑ j ∈ range (m/2-1), f m (j+2))) * (2*m).factorial := by
  have hl : (univ : Finset (Deal m)).filter admissible ⊆
      layer m 0 ∪ (range (m/2-1)).biUnion (fun j => layer m (j+2)) :=
    fun _ hp => admissible_mem (mem_filter.mp hp).2
  calc
    _ ≤ (((layer m 0).card + ∑ j ∈ range (m/2-1), (layer m (j+2)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hl).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _)))
    _ ≤ 1 * ((2*m).factorial : ℝ) +
        ∑ j ∈ range (m/2-1), (2*(m:ℝ)+2)*f m (j+2)*(2*m).factorial := by
      rw [Nat.cast_add,Nat.cast_sum]
      apply add_le_add
      · simpa [f] using layer_card (m:=m) (t:=0) (by omega)
      · refine sum_le_sum fun j hj => ?_
        have := mem_range.mp hj
        simpa using layer_card (m:=m) (t:=j+2) (by omega)
    _ = _ := by rw [← sum_mul, ← mul_sum, ← add_mul]

end
end PetalProbability

#print axioms PetalProbability.occupied_card
#print axioms PetalProbability.baseChoices_card
#print axioms PetalProbability.baseCases
#print axioms PetalProbability.onePair
#print axioms PetalProbability.fibreBound
#print axioms PetalProbability.assigned_card
#print axioms PetalProbability.layer_card
#print axioms PetalProbability.admissible_mem
#print axioms PetalProbability.admissible_card
