import ShieldPlain

/-! Lifting an internal deletion with no change of height cut. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {a b z B : Nat} {p q t l r : Word}

def shrink (a b i : Nat) := if i<min a b then i else i-2

theorem lift_minus_trace (fr : z∉t) (ab : a+1=b ∨ b+1=a)
    (bound : max a b < (l++a::b::r).length)
    (good : a∉l++r ∧ b∉l++r) :
    ∃ u v, CyclicEq (surround z t (l++a::b::r)) u ∧ TMinusAtHead u v ∧
      CyclicEq v (surround z t ((l++r).map (shrink a b))) := by
  let N := l.length + r.length
  let f := shrink (a+z) (b+z)
  let U := raised z l
  let V := raised z r ++ t.map (shift z (N+2))
  have num : (l++a::b::r).length = N+2 := by simp [N,Nat.add_assoc]
  have e : surround z t (l++a::b::r) = U ++ (a+z)::(b+z)::V := by
    simp only [surround,num,U,V,raised,List.map_append,List.map_cons,List.append_assoc,
      List.cons_append]
  have mid (s : Word) (hs : ∀ i∈s,i≠a ∧ i≠b) :
      (raised z s).map f = raised z (s.map (shrink a b)) := by
    simp only [raised,List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨ha,hb⟩ := hs _ hi
    simp only [Function.comp_apply,f,shrink];split <;> split <;> omega
  have ht : (t.map (shift z (N+2))).map f=t.map (shift z N) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have : i≠z := fun g => fr (g ▸ hi)
    rw [num] at bound
    simp only [Function.comp_apply,f,shrink,shift];split <;> split <;> omega
  have no (i : Nat) (hi : i∈l++r) : i≠a ∧ i≠b :=
    ⟨fun k => good.1 (k ▸ hi),fun k => good.2 (k ▸ hi)⟩
  have d : surround z t ((l++r).map (shrink a b)) = U.map f ++ V.map f := by
    simp only [surround,List.length_map,List.length_append,List.map_append,V,U,ht,
      mid l (by intro i hi;exact no i (by simp [hi])),
      mid r (by intro i hi;exact no i (by simp [hi]))]
    simp [raised,N]
  rw [e,d]
  refine ⟨_,(V++U).map f,swapCut U ((a+z)::(b+z)::V),
    ⟨a+z,b+z,V++U,rfl,by omega,rfl⟩,?_⟩
  rw [List.map_append]
  exact swapCut _ _

theorem lift_minus (fr : z∉t) (ab : a+1=b ∨ b+1=a)
    (bound : max a b < (l++a::b::r).length)
    (good : a∉l++r ∧ b∉l++r) (cap : (l++a::b::r).length+t.length≤B) :
    Plain B (surround z t (l++a::b::r)) (surround z t ((l++r).map (shrink a b))) := by
  obtain ⟨u,v,c,g,d⟩ := lift_minus_trace fr ab bound good
  have h : (surround z t (l++a::b::r)).length≤B := by rw [length];exact cap
  have hu : u.length≤B := (cyclicEq_length c) ▸ h
  have hv := tMinusAtHead_length g
  exact (cut c h).trans (.cons hu (.delete g) (cut d (by omega)))

end HardPetal.Shield
#print axioms HardPetal.Shield.lift_minus
