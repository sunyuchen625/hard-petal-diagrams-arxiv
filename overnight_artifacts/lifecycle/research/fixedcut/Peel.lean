import HighBands

/-! Simultaneous extreme pairs turn into two ordinary consecutive
deletions at the unique height gap. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega
variable {A C p : Word} {z h N : Nat}

private theorem two (h : Nat) (A C : Word) :
    Down (band h 4 A ++ [h+1,h+2] ++ band h 4 C ++ [h+3,h]) (A++C) := by
  have a := delete (band h 4 A) (band h 4 C ++ [h+3,h]) (h+1) (h+2) (.inl rfl)
  have b := delete (band h 2 A ++ band h 2 C) [] (h+1) h (.inr rfl)
  simp (disch:=omega) only [List.map_append,List.map_cons,List.map_nil,lower (k:=2),
    lower (k:=0),band_zero] at a b
  simp +arith [dec,List.append_assoc] at a b ⊢
  exact a.trans b

private theorem high_two (A : Word) (r : ∀ x∈A, x<z+h) :
    (raised 2 A).map (origin (z+2) (h+2))=band h 4 (A.map (origin z h)) := by
  simp only [raised,band,List.map_map]
  apply List.map_congr_left
  intro i hi
  have := r i hi
  simp only [Function.comp_apply,origin,skip]
  repeat' split
  all_goals omega

theorem peel (hp : IsPetalWord p)
    (hq : IsPetalWord (A++C)) (hl : (A++C).length=N) (hz : z<N) :
    Down (anchored (z+2) p (raised 2 A ++ [N+3,0] ++ raised 2 C ++ [1,N+2]))
      (anchored z p (A++C)) := by
  have hi : z<(A++C).length := by omega
  have lt := inflated_range hp hq hi
  let h:=p.length+N-1-z
  have l : z+h=p.length+N-1 := by have:=hp.2.1; unfold h; omega
  rw [hl,cat,← l] at lt
  have a:=high_two (z:=z) (h:=h) (inflate z p A) (fun i e => lt i (List.mem_append_left _ e))
  have c:=high_two (z:=z) (h:=h) (inflate z p C) (fun i e => lt i (List.mem_append_right _ e))
  have lo : inflate (z+2) p [N+3,0]=[p.length+N-1+3,0] := by
    have:=hp.2.1
    simp [inflate,image,show ¬N+3<z+2 by omega,show N+3≠z+2 by omega]; omega
  have hi' : inflate (z+2) p [1,N+2]=[1,p.length+N-1+2] := by
    have:=hp.2.1
    simp [inflate,image,show ¬N<z by omega,show N≠z by omega]; omega
  have len : p.length+(raised 2 A ++ [N+3,0] ++ raised 2 C ++ [1,N+2]).length-1-(z+2)=h+2 := by
    simp only [List.length_append] at hl
    simp [raised]; omega
  have f : origin (z+2) (h+2) (p.length+N-1+3)=h+1 := by unfold origin; split <;> omega
  have g : origin (z+2) (h+2) (p.length+N-1+2)=h := by unfold origin; split <;> omega
  have f0 : origin (z+2) (h+2) 0=h+2 := rfl
  have f1 : origin (z+2) (h+2) 1=h+3 := rfl
  unfold anchored
  rw [len,hl]
  simp only [cat,lo,hi',inflate_raised _ _ _ _ hp.2.1,List.map_append,List.map_cons,
    List.map_nil,a,c,f,g,f0,f1]
  exact two h _ _

theorem anchored_cut (p a b : Word) (z : Nat) :
    Down (anchored z p (a++b)) (anchored z p (b++a)) := by
  unfold anchored
  rw [cat,cat,List.map_append,List.map_append,List.length_append,List.length_append,
    Nat.add_comm b.length a.length]
  exact Down.rebase _ _

end HardPetal.Fixed
#print axioms HardPetal.Fixed.peel
