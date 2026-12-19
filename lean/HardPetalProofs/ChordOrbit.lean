import ChordLock
import HardPetal.Lemma21

/-! Identify the symmetry closure in the criterion with the orbit of
Lemma 2.1. No additional moves and no mirror are used. -/
namespace HardPetal.Chords
open HardPetal.Omega

theorem spin_eq_mod {N r x : Nat} (hr : r<N) (hx : x<N) :
    spin N r x = (x+r)%N := by
  unfold spin
  split
  · rename_i h; exact (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega : N ≤ x+r),Nat.mod_eq_of_lt (by omega)]

theorem shift_recut {p : Word} (hp : IsPetalWord p) (r : Nat) :
    Recut p (p.map fun x => (x+r)%p.length) := by
  induction r with
  | zero =>
    have eq : p.map (fun x => (x+0)%p.length) = p.map id := by
      apply List.map_congr_left
      intro x hx; simp [Nat.mod_eq_of_lt (hp.mem_lt hx)]
    rw [eq,List.map_id]
    exact .refl _
  | succ r ih =>
    convert ih.turn using 1
    simp only [rotHeight,List.length_map,List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply,Nat.mod_add_mod,Nat.add_assoc]

theorem recut_iff_orbit {p q : Word} (hp : IsPetalWord p) :
    Recut p q ↔ InDihedralOrbit p q := by
  constructor
  · intro h
    induction h with
    | refl => exact orbit_self hp
    | cut _ hc ih => exact orbit_cyclic ih hc
    | turn _ ih => exact orbit_rot hp ih
    | flip _ ih => exact orbit_sym hp ih
  · rintro ⟨r,s,rev,hr,rfl⟩
    have h : Recut p (p.map (spin p.length r)) := by
      have eq : p.map (spin p.length r) = p.map (fun x => (x+r)%p.length) := by
        apply List.map_congr_left
        intro x hx; exact spin_eq_mod hr (hp.mem_lt hx)
      rw [eq]; exact shift_recut hp r
    cases rev
    · exact .cut h ⟨s,rfl⟩
    · exact .cut h.flip ⟨s,rfl⟩

theorem closure_iff_orbit {p : Word} (hp : IsPetalWord p) :
    inClosure p ↔ ∃ r q w v, InDihedralOrbit p r ∧ TPlusStep r q ∧
      InDihedralOrbit q w ∧ XMoveAtZero w v := by
  have valid {r q : Word} (hr : InDihedralOrbit p r) (hi : TPlusStep r q) : IsPetalWord q := by
    obtain ⟨j,m,s,hj,hm,rfl⟩ := hi
    exact (((recut_iff_orbit hp).mpr hr).petal hp).tPlusAt _ _ hj hm s
  constructor
  · rintro ⟨r,q,w,v,hr,hi,hw,hv⟩
    have hs := (recut_iff_orbit hp).mp hr
    exact ⟨_,_,_,_,hs,hi,(recut_iff_orbit (valid hs hi)).mp hw,hv⟩
  · rintro ⟨r,q,w,v,hr,hi,hw,hv⟩
    exact ⟨_,_,_,_,(recut_iff_orbit hp).mpr hr,hi,(recut_iff_orbit (valid hr hi)).mpr hw,hv⟩

/-- The next insertion is never uniformly blocked. Even without
assuming that p is rigid, the first inserted pair gives a unit edge. -/
theorem two_insertions {p q : Word} (hp : IsPetalWord p) (hn : 3 ≤ p.length)
    (hi : TPlusStep p q) : direct q := by
  obtain ⟨j,m,r,hj,hm,rfl⟩ := hi
  have hv := hp.tPlusAt j m hj hm r
  apply chord_to_direct hv
  · rw [tPlusAt_length _ _ _ _ hj]; omega
  have hc := tPlusAt_cyclicEq_zero p j m hj r
  have hu := (Recut.cut (.refl _) hc).petal hv
  have ht : ∃ z, TMinusAtHead (tPlusAt (rotPos j p) 0 m r) z := by
    cases r
    · exact ⟨_,m,m+1,_,rfl,.inl rfl,rfl⟩
    · exact ⟨_,m+1,m,_,rfl,.inr rfl,rfl⟩
  obtain ⟨_,h⟩ := ht
  obtain ⟨w,c,g⟩ := unit_chord hu h
  exact ⟨w,cyclicEq_trans hc c,g⟩

end HardPetal.Chords
#print axioms HardPetal.Chords.closure_iff_orbit
#print axioms HardPetal.Chords.two_insertions
