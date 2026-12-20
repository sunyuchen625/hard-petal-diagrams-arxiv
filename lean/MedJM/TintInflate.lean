import TintReflect

namespace HardPetal.Tint
open Sign (Near up)
noncomputable section
variable {a b : ℕ} {p : Word} {L : Dual} {d : Dye}

def expand (v : Vec) : Vec := fun i => v (i-2)
def lower (v : Vec) : Vec := fun i => v (i+2)
def restrict (L : Dual) := carried L (fun i => i-2)

theorem eval (L : Dual) (v : Vec) : restrict L v=L (expand v) := rfl

theorem mask_up (d : Dye) (p : Word) : mask d (up p)=expand (mask d p) := by
  funext i
  induction p generalizing d with
  | nil => rfl
  | cons x p ih =>
    have k : test d (x+2) i=test d x (i-2) := by unfold test; split_ifs <;> first | rfl | omega
    change test d (x+2) i*mask d.turn (up p) i=test d x (i-2)*mask d.turn p (i-2)
    rw [k,ih]
    rfl

def localWeight (d : Dye) (a : ℕ) := if a=0 then d else d.turn

theorem mask_pair (d : Dye) (h : Near a b) (p : Word) :
    mask d (a::b::up p) = expand (mask d p) + ((localWeight d a).u-1) • delta 1 := by
  rw [cons,cons,Dye.next,mask_up]
  funext i
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,expand,delta]
  by_cases k : i=1
  · subst i
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [test,atZero,localWeight]
  · have e : test d a i * test d.turn b i=1 := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        unfold test <;> split_ifs <;> first | omega | simp
    rw [←mul_assoc,e,one_mul,ite_eq_right k,mul_zero,add_zero]

theorem mask_last (d : Dye) (h : b≤1) (p : Word) :
    mask d.turn (b::up p) = d.turn.u • expand (mask d p) + (1-d.turn.u) • delta 0 +
      (test d.turn b 1-d.turn.u) • delta 1 := by
  rw [cons,Dye.next,mask_up]
  funext i
  rcases i with _|_|i
  · simp [test,expand,delta,atZero]
  · simp [expand,delta,atZero]
  · have k : b < i+2 := by omega
    simp [test,k,delta]

theorem zero_middle (h : Near a b) (c : Clear d L (a::b::up p)) : L (delta 1)=0 := by
  have z := (c [a,b] (up p) rfl).1 (by simp)
  have e := mask_pair d h []
  change mask d [a,b]=1+((localWeight d a).u-1) • delta 1 at e
  rw [e,map_add,c.one,zero_add,map_smul,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (localWeight d a).neq)

theorem functional_zero (u : L (delta 0)=0) (v : L (delta 1)=0) (e : restrict L=0) :
    L=0 := by
  ext w
  have a : w=expand (lower w)+(w 0-w 2) • delta 0+(w 1-w 2) • delta 1 := by
    funext i
    rcases i with _|_|i <;> simp [expand,lower,delta]
  have b : L (expand (lower w))=0 := DFunLike.congr_fun e (lower w)
  change L w=0
  rw [a,map_add,map_add,b,map_smul,map_smul,u,v,smul_zero,smul_zero,zero_add,zero_add]

end
end HardPetal.Tint
