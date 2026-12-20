import Anchored

/-! The anchored eight-label calculation carries an arbitrary high tail. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega
variable {A B C P Q R p q u : Word} {z h : Nat}

private theorem high (A : Word) (r : ∀ x∈A, x<z+h) :
    (A.map (·+10)).map (origin (z+10) h)=
      band (h+1) 8 (band h 2 (A.map (origin z h))) := by
  simp only [band,List.map_map]
  apply List.map_congr_left
  intro i hi
  have := r i hi
  simp only [Function.comp_apply,origin,skip]
  repeat' split
  all_goals omega

private theorem recut (r : ∀ x∈A++B++C,x<z+h) :
    CyclicEq ((reductionWord A B C).map (origin (z+10) h))
      (eight (h+1) (band h 2 (B.map (origin z h)))
        (band h 2 (C.map (origin z h)) ++ [h+1,h] ++ band h 2 (A.map (origin z h)))) := by
  have a:=high (z:=z) (h:=h) A (fun x e => r x (by simp [e]))
  have b:=high (z:=z) (h:=h) B (fun x e => r x (by simp [e]))
  have c:=high (z:=z) (h:=h) C (fun x e => r x (by simp [e]))
  have app (L T : Word) : band (h+1) 8 (L++T)=band (h+1) 8 L++band (h+1) 8 T :=
    List.map_append
  have ends : band (h+1) 8 [h+1,h]=[h+9,h] := by simp [band,skip]
  have low (x : Nat) (hx : x<10) : origin (z+10) h x=h+x := ite_eq_left (by omega)
  unfold reductionWord eight
  simp (disch := decide) only [List.map_append,a,b,c,List.map_cons,List.map_nil,low,app,ends]
  let first:=[h]++band (h+1) 8 (band h 2 (A.map (origin z h)))
  let rest:=[h+1,h+7,h+4,h+6]++band (h+1) 8 (band h 2 (B.map (origin z h)))++
    [h+2,h+5,h+3,h+8]++band (h+1) 8 (band h 2 (C.map (origin z h)))++[h+9]
  simpa [first,rest,List.append_assoc] using swapCut first rest

private theorem last (h : Nat) (A B C : Word) :
    Down (band h 2 B ++ (band h 2 C ++ [h+1,h] ++ band h 2 A)) (A++B++C) := by
  have t := delete (band h 2 B ++ band h 2 C) (band h 2 A) (h+1) h (.inr rfl)
  simp (disch:=omega) only [List.map_append,lower (k:=0),band_zero] at t
  simpa [List.append_assoc] using t.trans (Down.rebase (B++C) A)

theorem reduce_high (r : ∀ x∈A++B++C,x<z+h) (e : h≤(A++B++C).length)
    (o : B.length%2=1) (odd : (A++B++C).length%2=1) :
    Opening ((reductionWord A B C).map (origin (z+10) h))
      ((A++B++C).map (origin z h)) := by
  simp only [List.length_append] at e odd
  rw [List.map_append,List.map_append]
  refine Opening.start ?_ (recut r)
  refine (reduce_eight _ _ _ ?_ ?_ ?_).finish (last _ _ _ _)
  · simpa
  · simp; omega
  · simp; omega

theorem carry (hp : IsPetalWord p) (hq : IsPetalWord q)
    (src : q=reductionWord P Q R) (odd : Q.length%2=1)
    (tail : P++Q++R=u) (hz : z<u.length)
    (rest : Down (anchored z p u) p) :
    Opening (anchored (z+10) p q) p := by
  obtain ⟨val,len⟩:=tail_valid hq src odd tail
  have par := (parity hp.1 z u).trans val.1
  have range := inflated_range hp val hz
  have sz := size val hz p
  have l : p.length+q.length-1-(z+10)=p.length+u.length-1-z := by omega
  have h : z+(p.length+u.length-1-z)=p.length+u.length-1 := by have:=hp.2.1; omega
  have g := (parity hp.1 z Q).trans odd
  refine Opening.finish ?_ rest
  unfold anchored
  rw [l,src,high_bands hp.2.1]
  subst u
  rw [cat,cat] at sz par range ⊢
  apply reduce_high _ _ g par
  · rw [h]; exact range
  · omega

end HardPetal.Fixed
#print axioms HardPetal.Fixed.carry
