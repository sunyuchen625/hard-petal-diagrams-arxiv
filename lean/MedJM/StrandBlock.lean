import StrandPath

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

open Loom (strip zone before untilRow gap_len before_next slot rooms inter phase slots_disjoint inter_disjoint separate enter exit)

def through (i : ℕ) (b : Bool) := ∀ x∈g.others i,
    (x<g.c i ↔ b=true) ∧ (x<g.c (i+D) ↔ b=false)

def follows (σ : ℕ → Option Bool) := ∀ i<N, match σ i with
  | none => ∀ x∈g.others i, x<g.c i ↔ x<g.c (i+D)
  | some b => g.through i b

theorem size (h : i<N) : (g.others i).card=D-1 := by
  have t := g.card h.le
  rw [g.from_set,Finset.card_insert_of_notMem (fun e => (g.different h e).1 rfl)] at t
  omega

theorem silent_of (m : ∀ x∈g.others i, x<g.c i ↔ x<g.c (i+D)) : g.silent i := by
  rw [silent,g.from_order,g.to_order,order,order,Finset.filter_congr m]

theorem dimensions (h : i<N) {b : Bool} (p : g.through i b) :
    g.fromLane i=endLane D b ∧ g.toLane i=endLane D (!b) := by
  have a : (g.others i).filter (·<g.c i)=(g.others i).filter (fun _ => b=true) :=
    Finset.filter_congr (fun x k => (p x k).1)
  have c : (g.others i).filter (·<g.c (i+D))=(g.others i).filter (fun _ => b=false) :=
    Finset.filter_congr (fun x k => (p x k).2)
  rw [g.from_order,g.to_order,order,order,a,c]
  cases b <;> simp [endLane,g.size h]

theorem taut (h : i<N) {b : Bool} (p : g.through i b) :
    g.tight i=bar (endLane D b) (endLane D (!b)) (tick i) 1 := by
  obtain ⟨l,r⟩ := g.dimensions h p
  have w := g.count
  have v : (0:ℝ)<↑(D-1) := by exact_mod_cast (show 0<D-1 by omega)
  have ne : endLane D b≠endLane D (!b) := by cases b <;> simp [endLane,v.ne,v.ne']
  rw [tight,l,r,ite_eq_right ne]

theorem side_eq (h : i<N) {b : Bool} (p : g.through i b) (u : j∈Ioo i (i+D)) :
    g.under i j=side (tick i) b (order (g.others i) (g.c j)) := by
  have m := (g.other_at (i:=i) (x:=g.c j)).mpr ⟨j,u.1,u.2,rfl⟩
  have pairs := p _ m
  have ne := g.different h m
  rw [under,side,pos,pos,g.before_ord h,g.after_ord h]
  cases b <;> simp at pairs ⊢ <;> grind


theorem active_block (h : i<N) {b : Bool} (p : g.through i b) :
    g.tight i ∪ (⋃ j∈Ioo i (i+D), g.under i j)=block D (tick i) b := by
  rw [g.taut h p,block]
  congr 1
  ext x
  simp only [mem_iUnion,mem_Iio]
  constructor
  · rintro ⟨j,t,z⟩
    have u := g.other_at.mpr ⟨j,t.1,t.2,rfl⟩
    rw [g.side_eq h p t] at z
    exact ⟨_,(small u).trans_eq (g.size h),z⟩
  rintro ⟨j,t,z⟩
  have a := Finset.mem_range.mpr t
  rw [←g.size h,←all_orders] at a
  obtain ⟨y,l,e⟩ := Finset.mem_image.mp a
  obtain ⟨k,r,s,rfl⟩ := g.other_at.mp l
  exact ⟨k,⟨r,s⟩,by rw [g.side_eq h p ⟨r,s⟩,e];exact z⟩

theorem silent_block (h : i<N) (p : g.silent i) :
    g.tight i ∪ (⋃ j∈Ioo i (i+D), g.under i j)=band D (tick i-1) (tick i+1) := by
  have f (j : ℕ) (m : j∈Ioo i (i+D)) : g.under i j=zone i (g.pos i j) := by
    rw [under,pos,pos,←g.silent_eq h p (g.other_at.mpr ⟨j,m.1,m.2,rfl⟩)]
    rfl
  change _=⋃ j∈Iio D, zone i j
  have w : Ico i (i+D)=insert i (Ioo i (i+D)) := by
    have := g.count;ext; simp only [mem_Ico,mem_Ioo,mem_insert_iff];omega
  rw [tight,ite_eq_left (show g.fromLane i=g.toLane i from p),←g.reindex h.le (zone i),
    w,biUnion_insert,fromLane]
  exact congrArg _ (Set.iUnion₂_congr f)

end Web

end
end HardPetal.Strand
