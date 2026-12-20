import SignSmall

namespace HardPetal.Sign
open Omega PetalSmall MedJM
variable {p q : Word} {n : ℕ}

theorem shift_path (h : IsPetalWord p) (j : ℕ) (k : j<p.length) :
    ReachableNonincreasing p (p.map (spin p.length j)) := by
  induction j with
  | zero =>
    have e : ∀ x∈p, spin p.length 0 x=id x := by
      intro x m; simp [spin,h.mem_lt m]
    rw [List.map_congr_left e,List.map_id]; exact .refl _
  | succ j ih =>
    have e : p.map (spin p.length (j+1))=rotHeight (p.map (spin p.length j)) := by
      rw [rotHeight,List.length_map,List.map_map]
      apply List.map_congr_left
      intro x m
      have s := spin_lt (by omega : j<p.length) (h.mem_lt m)
      simp only [Function.comp_apply]
      have r := h.mem_lt m
      by_cases a : spin p.length j x + 1=p.length
      · rw [a,Nat.mod_self]; unfold spin at a s ⊢; split_ifs at * <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        unfold spin at a s ⊢; split_ifs at * <;> omega
    rw [e]
    exact (ih (by omega)).trans (.step .rot (rotHeight_length _).le (.refl _))

theorem orbit_path (h : IsPetalWord p) (t : InDihedralOrbit p q) : ReachableNonincreasing p q := by
  obtain ⟨r,s,rev,k,rfl⟩ := t
  have a := shift_path h r k
  cases rev
  · exact a.trans (.step (.cyclic ⟨s,rfl⟩) (rotPos_length _ _).le (.refl _))
  · exact a.trans (.step .sym (symWord_length _).le
      (.step (.cyclic ⟨s,rfl⟩) (rotPos_length _ _).le (.refl _)))

theorem start (h : IsPetalWord p) (e : p.length=n+1) :
    ∃ q, CyclicEq p q ∧ q∈words n := by
  have m : 0∈p := h.perm_range.mem_iff.mpr (List.mem_range.mpr h.2.1)
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m
  have z : CyclicEq (a++0::b) (0::b++a) := by
    refine ⟨a.length,?_⟩
    rw [rotPos,ite_eq_right (by omega : (a++0::b).length≠0),
      Nat.mod_eq_of_lt (by simp),List.drop_left,List.take_left]
  refine ⟨_,z,(enumerates _ n).mpr ⟨b++a,rfl,?_⟩⟩
  have k := (z.isPetalWord h).perm_range
  rw [←cyclicEq_length z,e,List.range_succ_eq_map] at k
  exact k.cons_inv

theorem short_step (h : IsPetalWord p) (l : 3≤p.length) (k : p.length≤7) (t : Same p [0]) :
    ∃ q, ReachableNonincreasing p q ∧ q.length+2=p.length := by
  obtain ⟨q,e,b⟩ := start (n:=p.length-1) h (by omega)
  have u := e.isPetalWord h
  have f := cyclicEq_length e
  have g : HasModUnitGap q := by
    by_contra z
    have := h.1
    have a := normalized (by omega) b ((gapFree_iff u).mpr z)
    exact excluded a (.trans _ _ _ (.rel _ _ ⟨u,.cyclic (cyclicEq_symm e)⟩) t)
  obtain ⟨r,s,v,d⟩ := (orbit_admits_deletion_iff u (by omega)).mpr g
  have x := orbit_path u v
  obtain ⟨i,j,y,_,rfl⟩ := v
  have m := orbitWord_length q i j y
  have w := tMinusAtHead_length d
  exact ⟨s,.step (.cyclic e) f.ge (x.trans (.step (.tMinus d) (by omega) (.refl _))),by omega⟩

end HardPetal.Sign
