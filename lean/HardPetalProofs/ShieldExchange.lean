import ShieldMinus

/-! Lifting an exchange whose base has even index within the block.
Deleting the base leaves even lists on both sides. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {a b z B m w : Nat} {p q t l r : Word}

theorem pair_shift (z a b x y : Nat) :
    samePair (x+z) (y+z) (a+z) (b+z) = samePair x y a b := by
  apply Bool.eq_iff_iff.mpr
  simp [samePair]

theorem good_shift (z x y : Nat) (mw : m+2≤w) :
    validOtherPair (m+z) (w+z) (x+z) (y+z)=validOtherPair m w x y := by
  have eq (i : Nat) : (decide (m+z+2 ≤ i+z && i+z ≤ w+z-1)) =
      (decide (m+2 ≤ i && i ≤ w-1)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.and_eq_true]
    omega
  rw [validOtherPair,show w+z+1=w+1+z by omega,show m+z+1=m+1+z by omega,pair_shift,pair_shift,eq,eq]
  rfl

theorem no_shift (m w : Nat) (a : Nat) :
    swapMW (m+z) (w+z) (a+z) = swapMW m w a + z := by
  simp only [swapMW,show w+z+1=w+1+z by omega,show m+z+1=m+1+z by omega,
    Nat.add_right_cancel_iff]
  repeat (first | split | omega)

theorem lift_exchange_trace (fr : z∉t) (hz : z≤t.length) (even : t.length%2=0)
    (le : l.length%2=0) (re : r.length%2=0) (ge : 5≤(l++a::r).length)
    (ok : isValidXMW (pairsAdj (r++l)) (l++a::r).length m w) :
    ∃ u v, CyclicEq (surround z t (l++a::r)) u ∧ XMoveAtZero u v ∧
      CyclicEq v (surround z t ((l++a::r).map (swapMW m w))) := by
  let N := (l++a::r).length
  let U := raised z l
  let E := t.map (shift z N)
  let V := raised z r ++ E
  let f := swapMW (m+z) (w+z)
  simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨mw,wn⟩,outer⟩,inner⟩,rest⟩ := ok
  have num : N=l.length+r.length+1 := by simp [N,Nat.add_assoc]
  have high : w+1<N := wn
  have cross (i : Nat) (hi : i∈E) : i<z ∨ z+N ≤ i := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact interval (by omega) (fun e => fr (e ▸ hx))
  have src : surround z t (l++a::r)=U++(a+z)::V := by
    simp [surround,raised,U,V,E,N]
  have fixed : E.map f=E := by
    conv => rhs; rw [← List.map_id E]
    apply List.map_congr_left
    intro i hi
    have := cross i hi
    simp only [id,f,swapMW]
    repeat (first | split | omega)
  have map (p : Word) : raised z (p.map (swapMW m w))=(raised z p).map f := by
    rw [raised,raised,List.map_map,List.map_map]
    exact List.map_congr_left (fun i _ => (no_shift m w i).symm)
  have dst : surround z t ((l++a::r).map (swapMW m w)) =
      (U++(a+z)::V).map f := by
    rw [surround,List.length_map,map]
    change _ ++ E = _
    rw [← fixed]
    conv => lhs;rw [← List.map_append]
    exact congrArg (List.map f) src
  have decomp : List.Perm (pairsAdj (V++U)) (
        (pairsAdj (r++l)).map (fun e => (e.1+z,e.2+z)) ++ pairsAdj E) := by
    have er : (raised z r).length%2=0 := by simpa [raised] using re
    have ee : E.length%2=0 := by simpa [E] using even
    rw [show V=raised z r++E from rfl,List.append_assoc,pairsAdj_append_even _ _ er,
      pairsAdj_append_even _ _ ee,pairsAdj_append_even _ _ re,List.map_append,
      show U=raised z l from rfl]
    simp only [raised,pairsAdj_map,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have mem (x y : Nat) :
      (x,y)∈pairsAdj (V++U) ↔
      (∃ i j, (i,j)∈pairsAdj (r++l) ∧ i+z=x ∧ j+z=y) ∨ (x,y)∈pairsAdj E := by
    rw [decomp.mem_iff,List.mem_append,List.mem_map]
    simp
  have find (x y : Nat) (h : ∃ e∈pairsAdj (r++l),samePair e.1 e.2 x y) :
      ∃ e∈pairsAdj (V++U),samePair e.1 e.2 (x+z) (y+z) := by
    obtain ⟨⟨i,j⟩,hi,s⟩ := h
    exact ⟨(i+z,j+z),(mem _ _).mpr (.inl ⟨_,_,hi,rfl,rfl⟩),by rw [pair_shift];exact s⟩
  have len : ((a+z)::(V++U)).length=N+t.length := by
    simp [U,V,E,raised];omega
  have g : XMoveAtZero ((a+z)::(V++U)) (((a+z)::(V++U)).map f) := by
    refine ⟨by rw [len];omega,by rw [len];omega,m+z,w+z,by omega,by rw [len];omega,?_,?_,?_,rfl⟩
    · rw [show w+z+1=w+1+z by omega]; exact find _ _ outer
    · rw [show m+z+1=m+1+z by omega]; exact find _ _ inner
    · rintro ⟨x,y⟩ h
      rcases (mem _ _).mp h with ⟨i,j,ij,rfl,rfl⟩|hi
      · exact (good_shift z i j mw).trans (rest (i,j) ij)
      obtain ⟨hx,hy⟩ := mem_pairsAdj_mem E x y hi
      have off (i) (hi : i∈E) : ¬ (m+z+2 ≤ i ∧ i≤w+z-1) := by have := cross i hi;omega
      simp [validOtherPair,← Bool.decide_and,off x hx,off y hy]
  rw [src,dst]
  exact ⟨_,_,swapCut U ((a+z)::V),g,map_cut f (swapCut ((a+z)::V) U)⟩

theorem lift_exchange (fr : z∉t) (hz : z≤t.length) (even : t.length%2=0)
    (le : l.length%2=0) (re : r.length%2=0) (ge : 5≤(l++a::r).length)
    (ok : isValidXMW (pairsAdj (r++l)) (l++a::r).length m w)
    (cap : (l++a::r).length+t.length≤B) :
    Plain B (surround z t (l++a::r)) (surround z t ((l++a::r).map (swapMW m w))) := by
  obtain ⟨u,v,c,g,d⟩ := lift_exchange_trace fr hz even le re ge ok
  have h : (surround z t (l++a::r)).length≤B := by rw [length];exact cap
  have hu : u.length≤B := (cyclicEq_length c) ▸ h
  exact (cut c h).trans (.cons hu (.exchange g) (cut d (by rw [xMoveAtZero_length g]; exact hu)))

end HardPetal.Shield
#print axioms HardPetal.Shield.lift_exchange
