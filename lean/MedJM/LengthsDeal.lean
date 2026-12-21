import LengthsPlacement

namespace PetalProbability.Lengths
open Finset Chance Local Marks Series
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

/-- An actual marked deal on the shorter side. p sends heights to positions. -/
structure Cut (p : P m) where
  base : H m
  loc : H m
  slots : Order m
  width : ℕ
  small : width ≤ m
  points : Marked (readAt base loc slots p.symm) width
  filled : whole (occupied (readAt base loc slots p.symm) width)
  ok : clear p

namespace Cut
variable (r : Cut p)

def deal := readAt r.base r.loc r.slots p.symm
def inside := occupied r.deal r.width
def rows := r.inside.image Prod.fst
def height := p.symm r.base
def val (i : Slot m) := p.symm (layout r.base r.slots i)
def atRow (i : Option (Option (Fin m))) (d : Bool) := r.val (some (i,d))

theorem separate : separated r.deal :=
  readAt_separated ((gap_free p).mpr ((clean p).mp r.ok)) _ _ _
theorem both : liftPairs r.rows=r.inside := (whole_iff _).mp r.filled
theorem size : r.inside.card=2*r.rows.card :=
  (congrArg Finset.card r.both).symm.trans (by rw [liftPairs,card_product,card_univ,Fintype.card_bool,mul_comm])
theorem parts :
    r.rows.card≤m/2 ∧ (r.deal none).val∈baseChoices m r.rows.card ∧
    r.width=intervalSize r.rows.card (r.deal none).val :=
  baseCases r.small r.points r.separate r.size

theorem width_bounds : 2*r.rows.card≤r.width ∧ r.width≤2*r.rows.card+1 := by
  have k := r.parts.2.2
  unfold intervalSize at k;split at k <;> omega

theorem in_layer : r.deal∈layer m r.rows.card := by
  refine mem_biUnion.mpr ⟨_,r.parts.2.1,mem_biUnion.mpr ⟨r.inside,?_,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,r.size⟩,decide_eq_true r.filled⟩
  rw [←r.parts.2.2]
  exact mem_filter.mpr ⟨mem_univ _,r.points,rfl,rfl⟩

theorem val_inj : Function.Injective r.val :=
  fun _ _ e => (layout r.base r.slots).injective (p.symm.injective e)
theorem height_eq {k : ℕ} (e : (r.deal none).val=k) : r.height=r.loc▹k := by
  rw [←e,atN,Fin.ofNat_val_eq_self]
  change p.symm r.base=r.loc+(p.symm (positions r.base none)-r.loc)
  rw [Chance.base,add_sub_cancel]
theorem value (i : Slot m) {k : ℕ} (e : (r.deal i).val=k) : r.val i=r.loc▹k := by
  rw [←e,atN,Fin.ofNat_val_eq_self]
  change r.val i=r.loc+(r.val i-r.loc)
  rw [add_sub_cancel]

theorem matched (i : Option (Option (Fin m))) (d : Bool) :
    Match p r.height (r.atRow i d) (r.atRow i (!d)) := by
  have e : (!(orient r.slots i d)) = orient r.slots i (!d) := by
    have l := (orient r.slots i).injective.ne (show d≠(!d) by cases d <;> decide)
    cases u : orient r.slots i d <;> cases w : orient r.slots i (!d) <;>
      simp_all only [Bool.not_false,Bool.not_true,ne_eq,not_true_eq_false]
  unfold Match pairedPos height atRow val
  simp only [Equiv.apply_symm_apply]
  exact ⟨pairOrder r.slots i,orient r.slots i d,rfl,by rw [e];rfl⟩

theorem outer : Match p r.height r.loc (r.loc▹(r.width+3)) := by
  have h := r.matched none false
  rw [Bool.not_false,atRow,atRow,r.value _ r.points.left,r.value _ r.points.right,at0] at h
  exact h
theorem inner : Match p r.height (r.loc▹1) (r.loc▹(r.width+2)) := by
  have h := r.matched (some none) false
  rw [Bool.not_false,atRow,atRow,r.value _ r.points.innerLeft,r.value _ r.points.innerRight] at h
  exact h
end Cut

end
end PetalProbability.Lengths
