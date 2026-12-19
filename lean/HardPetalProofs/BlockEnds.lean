import BlockPeel

/-! Choosing the actual end strand matters. A terminal cyclic pair in the
negative case is removed across the reading cut. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

private theorem land (p : Word) :
    ReachableNonincreasing ([0] ++ raised 2 p ++ [1]) p := by
  have r := rebase_nonincreasing ([0] ++ raised 2 p) [1]
  have d := delete_pair_nonincreasing [] (raised 2 p) 1 0 (by decide)
  simp only [List.nil_append,List.cons_append] at d r
  rw [lower_raised _ _ _ _ (by decide) (by decide)] at d
  simpa [raised] using r.trans d

theorem plus_base (hp : IsPetalWord p) :
    ReachableNonincreasing (inflate 5 p (plusTail 0)) p := by
  have a := strip (A:=[0] ++ raised 4 p ++ [2]) (C:=[1,3])
    (a:=p.length+5) (b:=0) (N:=p.length+4) (by simp [raised]) (by
      intro x hx
      simp only [raised,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hx
      rcases hx with ((rfl|⟨j,hj,rfl⟩)|rfl) | rfl | rfl
      · omega
      · have := hp.mem_lt hj; omega
      · omega
      · omega
      · omega) (Or.inr ⟨rfl,rfl⟩)
  have b := delete_pair_nonincreasing ([0] ++ raised 4 p) [3] 2 1 (by decide)
  simp (disch := decide) only [List.map_append,List.map_cons,List.map_nil,lower_raised,
    List.append_assoc,List.cons_append,List.nil_append] at b
  have t := land p
  change ReachableNonincreasing (inflate 5 p [1,5,3,6,0,2,4]) p
  have eq : 6+p.length-1=p.length+5 := by omega
  simp [inflate,image,raised,List.map_map,Function.comp_def,eq,List.append_assoc] at a b t ⊢
  exact a.trans (b.trans t)

theorem minus_base (hp : IsPetalWord p) :
    ReachableNonincreasing (inflate 6 p (minusTail 0)) p := by
  have a := band_step hp (A:=[2,4,0]) (C:=[3,1])
    ((isPetalWordB_true_iff _).mp (by decide)) (N:=5) rfl (z:=4) (by decide)
  change ReachableNonincreasing (inflate 6 p (minusTail 0)) (inflate 4 p [2,4,0,3,1]) at a
  refine a.trans ?_
  have r := rebase_nonincreasing ([2] ++ raised 4 p ++ [0,3]) [1]
  have b := delete_pair_nonincreasing [] (raised 4 p ++ [0,3]) 1 2 (by decide)
  have c := delete_pair_nonincreasing (raised 2 p) [] 0 1 (by decide)
  simp (disch := decide) only [List.map_append,List.map_cons,List.map_nil,lower_raised,
    List.cons_append,List.nil_append,List.append_nil] at b c
  simp [inflate,image,raised,List.append_assoc] at r b c ⊢
  exact r.trans (b.trans c)

theorem plus_end (hp : IsPetalWord p) (t : Nat) :
    ReachableNonincreasing (inflate (2*t+5) p (plusTail t)) p := by
  induction t with
  | zero => exact plus_base hp
  | succ t ih =>
    rw [show 2*(t+1)+5=2*t+5+2 by omega]
    exact (plus_step hp t).trans ih

theorem minus_end (hp : IsPetalWord p) (t : Nat) :
    ReachableNonincreasing (inflate (2*t+6) p (minusTail t)) p := by
  induction t with
  | zero => exact minus_base hp
  | succ t ih =>
    rw [show 2*(t+1)+6=2*t+6+2 by omega]
    exact (minus_step hp t).trans ih

theorem thirteen (hp : IsPetalWord p) : once (inflate 12 p (word 13)) p := by
  refine carry hp (q:=word 13) ((isPetalWordB_true_iff _).mp (by decide))
    (P:=[1]) (Q:=[0]) (R:=[2]) rfl rfl (u:=[1,0,2]) rfl (z:=2) ?_
  have d := delete_pair_nonincreasing [] (raised 2 p) 1 0 (by decide)
  simp only [List.nil_append] at d
  rw [lower_raised _ _ _ _ (by decide) (by decide)] at d
  simpa [inflate,image,raised] using d

theorem fifteen (hp : IsPetalWord p) : once (inflate 10 p (word 15)) p := by
  refine carry hp (q:=word 15) ((isPetalWordB_true_iff _).mp (by decide))
    (P:=[3,1]) (Q:=[4]) (R:=[0,2]) rfl rfl (u:=[3,1,4,0,2]) rfl (z:=0) ?_
  let n := p.length
  let f (i : Nat) (x : Nat) := if x < i then x else x-2
  have keep (i) (hi : n≤i) : p.map (f i) = p := by
    conv => rhs; rw [← List.map_id p]
    exact List.map_congr_left (fun j hj => ite_eq_left (Nat.lt_of_lt_of_le (hp.mem_lt hj) hi))
  have r := rebase_nonincreasing ([n+2,n,n+3] ++ p) [n+1]
  have d := delete_pair_nonincreasing [] ([n,n+3] ++ p) (n+1) (n+2) (Or.inl rfl)
  have e := delete_pair_nonincreasing [] p n (n+1) (Or.inl rfl)
  rw [List.nil_append,List.nil_append,List.map_append,min_eq_left (by omega),keep (n+1) (by omega)] at d
  rw [List.nil_append,List.nil_append,min_eq_left (by omega),keep n le_rfl] at e
  simp at d
  have j : inflate 0 p [3,1,4,0,2]=([n+2,n,n+3] ++ p) ++ [n+1] := by
    simp [inflate,image,raised,n]; omega
  rw [j]
  exact r.trans (d.trans e)

theorem plus_carry (hp : IsPetalWord p) (t : Nat) :
    once (inflate (2*t+5+10) p (plusWord (t+4))) p := by
  obtain ⟨P,Q,R,src,odd,tail⟩ := plus_shape t
  exact carry hp (plusWord_valid (by omega)) src odd tail (plus_end hp t)

theorem minus_carry (hp : IsPetalWord p) (t : Nat) :
    once (inflate (2*t+6+10) p (minusWord (t+5))) p := by
  obtain ⟨P,Q,R,src,odd,tail⟩ := minus_shape t
  exact carry hp (minusWord_valid (by omega)) src odd tail (minus_end hp t)

end HardPetal.Block
#print axioms HardPetal.Block.plus_carry
#print axioms HardPetal.Block.minus_carry
