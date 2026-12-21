import LengthsShort

namespace PetalProbability.Lengths
open Finset Chance Local Marks Series
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def box (x : H m) := (range 9).image (atN x)
def abundant (x : H m) (p : P m) := ∃ G : Dinner.Graph m,
    G⊆box x ×ˢ box x ∧ Dinner.simple G ∧ G.card=4 ∧ Dinner.contains G p

namespace Cut
variable (r : Cut p)

def used : Finset (Option (Option (Fin m))) :=
  insert none (insert (some none) (r.rows.image fun i => some (some i)))
def chord (i : Option (Option (Fin m))) : Dinner.Edge m := (r.atRow i false,r.atRow i true)
def links := r.used.image r.chord

theorem in_used {i : Fin m} : some (some i)∈r.used ↔ i∈r.rows := by simp [used]

theorem links_card : r.links.card=r.rows.card+2 := by
  have k : Function.Injective r.chord :=
    fun _ _ e => (Prod.mk.inj (Option.some.inj (r.val_inj (Prod.mk.inj e).1))).1
  rw [links,card_image_of_injective _ k,used,card_insert_of_notMem (by simp),
    card_insert_of_notMem (by simp),card_image_of_injective]
  exact fun _ _ e => Option.some.inj (Option.some.inj e)

theorem simple : Dinner.simple r.links := by
  intro e t
  obtain ⟨i,_,rfl⟩ := mem_image.mp t
  constructor
  · exact (mate_ne (r.matched i false)).1
  intro l
  obtain ⟨j,_,d⟩ := mem_image.mp l
  have u : r.atRow j false=r.atRow i true := (Prod.mk.inj d).1
  have := (Prod.mk.inj (Option.some.inj (r.val_inj u))).2
  contradiction

theorem contained : Dinner.contains r.links p := by
  intro e u
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  exact pair_near (r.matched i false)

theorem small_all (g : r.rows.card=2) {i : Option (Option (Fin m))} (v : i∈r.used) (d : Bool) :
    r.atRow i d∈box r.loc := by
  have e := r.width_bounds
  have k : (r.deal (some (i,d))).val<9 := by
    rcases i with _|(_|i)
    · cases d
      · exact r.points.left.trans_lt (by decide)
      exact r.points.right.trans_lt (by omega)
    · cases d
      · exact r.points.innerLeft.trans_lt (by decide)
      exact r.points.innerRight.trans_lt (by omega)
    have t : (i,d)∈r.inside := by
      rw [←r.both,liftPairs]
      exact mem_product.mpr ⟨r.in_used.mp v,mem_univ _⟩
    have b := (mem_Ico.mp (mem_filter.mp t).2).2
    exact b.trans_le (by omega)
  exact mem_image.mpr ⟨_,mem_range.mpr k,(r.value _ rfl).symm⟩

theorem in_square (B : Finset (H m))
    (v : ∀ i∈r.used, ∀ d, r.atRow i d∈B) : r.links⊆B ×ˢ B := by
  intro e u
  obtain ⟨i,t,rfl⟩ := mem_image.mp u
  rw [mem_product]
  exact ⟨v i t false,v i t true⟩

theorem middle (g : r.rows.card=2) : abundant r.loc p :=
  ⟨r.links,r.in_square _ (fun _ h => r.small_all g h),r.simple,by rw [r.links_card,g],r.contained⟩
end Cut

end
end PetalProbability.Lengths
