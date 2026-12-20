import Prefix
import BlockShort

/-! Move the origin of the height circle once, when choosing the
initial word. The subsequent path must preserve this cut. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega
variable {A B P Q R p q : Word} {z h : Nat}

def origin (z h x : Nat) := if x<z then h+x else x-z

def anchored (z : Nat) (p q : Word) :=
  (inflate z p q).map (origin z (p.length+q.length-1-z))

theorem initial_recut (hp : IsPetalWord p) (hq : IsPetalWord q) (hz : z<q.length)
    (valid : IsPetalWord (inflate z p q)) :
    Recut (inflate z p q) (anchored z p q) := by
  let n := p.length+q.length-1
  have hzn : z<n := by have := hp.2.1; unfold n; omega
  have l : (inflate z p q).length=n := size hq hz p
  have g := shift_recut valid (n-z)
  rw [l] at g
  suffices eq : (inflate z p q).map (fun x => (x+(n-z))%n) = anchored z p q from eq ▸ g
  unfold anchored
  apply List.map_congr_left
  intro x hx
  have := valid.mem_lt hx
  rw [l] at this
  change (x+(n-z))%n=origin z (n-z) x
  unfold origin
  split
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega

theorem inner_fixed {h : Nat} (hp : IsPetalWord p) (hz : p.length≤h) (k : Nat) :
    band h k p=p := by
  change p.map (skip h k)=_
  conv => rhs; rw [← List.map_id p]
  apply List.map_congr_left
  intro i hi
  exact ite_eq_left (Nat.lt_of_lt_of_le (hp.mem_lt hi) hz)

theorem below_dec {h : Nat} (hp : IsPetalWord p) (hz : p.length≤h) :
    p.map (dec h)=p := by
  conv => rhs; rw [← List.map_id p]
  apply List.map_congr_left
  intro i hi
  exact ite_eq_left (Nat.lt_of_lt_of_le (hp.mem_lt hi) hz)

theorem carried (z h : Nat) (p : Word) : (raised z p).map (origin z h)=p := by
  simp +arith [raised,origin,List.map_map,Function.comp_def]

theorem origin_zero (h : Nat) : origin 0 h=id := by funext x; simp [origin]

theorem nine (hp : IsPetalWord p) : Opening (anchored 0 p (word 9)) p := by
  let n:=p.length
  have top : anchored 0 p (word 9) =
      (p++[n+1,n+4,n+2,n+7])++[n,n+6,n+3,n+5] := by
    change anchored 0 p [0,2,5,3,8,1,7,4,6] = _
    simp +arith [anchored,inflate,image,origin_zero,raised,n,List.append_assoc]
  have op:=reduce_eight n p [] hp.1 rfl (by simp [n])
  have eq : band n 8 p=p := inner_fixed hp le_rfl 8
  rw [top]
  apply Opening.start _ (swapCut _ _)
  simpa [eight,eq,List.append_assoc] using op

theorem eleven (hp : IsPetalWord p) : Opening (anchored 10 p (word 11)) p := by
  let n:=p.length
  have top : anchored 10 p (word 11) =
      [n,n+9]++([n+1,n+7,n+4,n+6]++p++[n+2,n+5,n+3,n+8]) := by
    change anchored 10 p [0,9,1,7,4,6,10,2,5,3,8] = _
    simp only [anchored,inflate,image,List.flatMap_cons,List.flatMap_nil]
    simp +arith [raised,List.map_map,Function.comp_def,origin,n]
  have op:=reduce_eight (n+1) p [n,n+1] hp.1 (by simp) (by simp [n])
  have eq : band (n+1) 8 p=p := inner_fixed hp (by unfold n; omega) 8
  have d : Down (p++[n,n+1]) p := by
    have a := delete p [] n (n+1) (.inl rfl)
    simpa [below_dec hp (le_refl p.length),n] using a
  rw [top]
  refine Opening.start ?_ (swapCut _ _)
  have hi : band (n+1) 8 [n,n+1] = [n,n+9] := by simp [band,skip]
  simpa +arith [eight,eq,hi,List.append_assoc] using op.finish d

end HardPetal.Fixed
#print axioms HardPetal.Fixed.nine
#print axioms HardPetal.Fixed.eleven
