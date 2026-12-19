import BlockEnds
import BlockEight

/-! The exceptional hosts in the actual height and traversal cuts of Ω. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

private theorem nine_eq (p : Word) : inflate 0 p (word 9) =
    p ++ [p.length+1,p.length+4,p.length+2,p.length+7] ++
      [p.length+0,p.length+6,p.length+3,p.length+5] := by
  change inflate 0 p [0,2,5,3,8,1,7,4,6] = _
  simp [inflate,image,raised,List.append_assoc]; omega

theorem nine (hp : IsPetalWord p) (hv : IsPetalWord (inflate 0 p (word 9))) :
    once (inflate 0 p (word 9)) p := by
  have s := shift_recut hv 8
  let n := p.length
  let f := fun x : Nat => (x+8)%(n+8)
  have eq (j : Nat) (h : j<8) : f (p.length+j)=j := by
    change (n+j+8)%(n+8)=j
    rw [show n+j+8 = j+(n+8) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h : p.map f=raised 8 p := by
    apply List.map_congr_left
    intro j hj; have := hp.mem_lt hj
    exact Nat.mod_eq_of_lt (by dsimp [n]; omega)
  have l : (inflate 0 p (word 9)).length=n+8 := by simp [nine_eq,n]
  have k : (inflate 0 p (word 9)).map f =
      (raised 8 p ++ [1,4,2,7]) ++ [0,6,3,5] := by
    rw [nine_eq]
    simp (disch := decide) only [List.map_append,List.map_cons,List.map_nil,h,eq]
  rw [l,k] at s
  have c := s.cut (swapCut _ _)
  have d : once (short p []) p := by simpa using shortCarry p [] hp.1 rfl
  exact d.before (by simpa [short,List.append_assoc] using c)

private theorem eleven_eq (p : Word) : inflate 10 p (word 11) =
    [0,9] ++ ([1,7,4,6] ++ raised 10 p ++ [2,5,3,8]) := by
  change inflate 10 p [0,9,1,7,4,6,10,2,5,3,8] = _
  simp [inflate,image]

theorem eleven (hp : IsPetalWord p) (hv : IsPetalWord (inflate 10 p (word 11))) :
    once (inflate 10 p (word 11)) p := by
  let n := p.length
  let f := fun x : Nat => (x+(n+9))%(n+10)
  have s := shift_recut hv (n+9)
  have eq (j : Nat) (lo : 1≤j) (hi : j≤9) : f j=j-1 := by
    dsimp [f]
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  have h : (raised 10 p).map f=raised 8 (raised 1 p) := by
    simp only [raised,List.map_map]
    apply List.map_congr_left
    intro j hj; have := hp.mem_lt hj
    dsimp [f,Function.comp_def,n]
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  have l : (inflate 10 p (word 11)).length=n+10 := by simp [eleven_eq,n,raised]
  have k : (inflate 10 p (word 11)).map f =
      [n+9,8] ++ ([0,6,3,5] ++ raised 8 (raised 1 p) ++ [1,4,2,7]) := by
    have z : f 0=n+9 := by unfold f; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [eleven_eq]
    simp (disch := decide) only [List.map_append,List.map_cons,List.map_nil,h,z,eq]
  rw [l,k] at s
  have c := s.cut (swapCut _ _)
  have d := shortCarry (raised 1 p) [n+1,0] (by simpa [raised] using hp.1) (by simp)
  have e := strip (A:=p) (C:=[]) (N:=n) (a:=n+1) (b:=0) (by simp [n])
    (by simp; exact fun _ hx => hp.mem_lt hx) (Or.inr ⟨rfl,rfl⟩)
  refine once.before (d.finish (by simpa using e)) ?_
  simpa [short,raised,List.append_assoc] using c

end HardPetal.Block
