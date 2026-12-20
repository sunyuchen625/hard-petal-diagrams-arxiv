import Peel

/-! All terminal paths are cyclic readings and ordinary deletions. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega
variable {p : Word}

private theorem land (hp : IsPetalWord p) :
    Down ([p.length] ++ p ++ [p.length+1]) p := by
  let n:=p.length
  have r:=Down.rebase ([n]++p) [n+1]
  have d:=delete [] p (n+1) n (.inr rfl)
  simpa [n,below_dec hp (le_refl p.length)] using r.trans d

theorem plus_base (hp : IsPetalWord p) :
    Down (anchored 5 p (plusTail 0)) p := by
  let n:=p.length
  have shape : anchored 5 p (plusTail 0)=
      [n+2]++p++[n+4,n,n+1,n+3,n+5] := by
    change anchored 5 p [1,5,3,6,0,2,4] = _
    simp +arith [anchored,inflate,image,raised,n,origin,List.map_map,Function.comp_def]
  have a:=delete ([n+2]++p++[n+4]) [n+3,n+5] n (n+1) (.inl rfl)
  have b:=delete ([n]++p) [n+3] (n+2) (n+1) (.inr rfl)
  have lo : p.map (dec n)=p := below_dec hp le_rfl
  have hi : p.map (dec (n+1))=p := below_dec hp (by unfold n; omega)
  rw [shape]
  simp only [List.map_append,List.map_cons,List.map_nil,min_eq_left (show n≤n+1 by omega),
    min_eq_right (show n+1≤n+2 by omega),lo,hi] at a b
  simp +arith [dec,List.append_assoc] at a b
  simpa [n,List.append_assoc] using a.trans (b.trans (land hp))

theorem minus_base (hp : IsPetalWord p) :
    Down (anchored 6 p (minusTail 0)) p := by
  have s := peel hp (A:=[2,4,0]) (C:=[3,1])
    ((isPetalWordB_true_iff _).mp (by decide)) (N:=5) rfl (z:=4) (by decide)
  change Down (anchored 6 p (minusTail 0)) (anchored 4 p [2,4,0,3,1]) at s
  let n:=p.length
  have shape : anchored 4 p [2,4,0,3,1]=([n+2]++p++[n,n+3])++[n+1] := by
    simp +arith [anchored,inflate,image,raised,n,origin,List.map_map,Function.comp_def,List.append_assoc]
  have r := Down.rebase ([n+2]++p++[n,n+3]) [n+1]
  have b := delete [] (p++[n,n+3]) (n+1) (n+2) (.inl rfl)
  have c := delete p [] n (n+1) (.inl rfl)
  rw [shape] at s
  have hi : p.map (dec (n+1))=p := below_dec hp (by unfold n; omega)
  simp [below_dec hp (le_refl p.length),n] at c
  simp only [List.map_append,min_eq_left (show n+1≤n+2 by omega),hi] at b
  simp +arith [dec] at b
  exact s.trans (r.trans (b.trans c))

theorem thirteen (hp : IsPetalWord p) : Opening (anchored 12 p (word 13)) p := by
  refine carry hp (q:=word 13) ((isPetalWordB_true_iff _).mp (by decide))
    (P:=[1]) (Q:=[0]) (R:=[2]) rfl rfl (u:=[1,0,2]) rfl (z:=2) (by decide) ?_
  have d:=delete [] p (p.length+1) p.length (.inr rfl)
  simpa +arith [anchored,inflate,image,raised,origin,List.map_map,Function.comp_def,
    below_dec hp (le_refl p.length)] using d

theorem fifteen (hp : IsPetalWord p) : Opening (anchored 10 p (word 15)) p := by
  refine carry hp (q:=word 15) ((isPetalWordB_true_iff _).mp (by decide))
    (P:=[3,1]) (Q:=[4]) (R:=[0,2]) rfl rfl (u:=[3,1,4,0,2]) rfl (z:=0) (by decide) ?_
  let n:=p.length
  have shape : anchored 0 p [3,1,4,0,2]=([n+2,n,n+3]++p)++[n+1] := by
    simp +arith [anchored,inflate,image,raised,n,origin_zero]
  have r:=Down.rebase ([n+2,n,n+3]++p) [n+1]
  have a:=delete [] ([n,n+3]++p) (n+1) (n+2) (.inl rfl)
  have b:=delete [] p n (n+1) (.inl rfl)
  have hi : p.map (dec (n+1))=p := below_dec hp (by unfold n; omega)
  rw [List.nil_append,List.nil_append,List.map_append,min_eq_left (by omega),hi] at a
  simp +arith [dec] at a
  simp [below_dec hp (le_refl p.length),n] at b
  rw [shape]
  exact r.trans (a.trans b)

end HardPetal.Fixed
#print axioms HardPetal.Fixed.plus_base
#print axioms HardPetal.Fixed.minus_base
#print axioms HardPetal.Fixed.thirteen
#print axioms HardPetal.Fixed.fifteen
