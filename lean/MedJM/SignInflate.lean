import SignReflect

/-! The two new gap coordinates. An even prefix containing the
inserted pair changes the weight only at gap 1. The extra even
suffix determines the weight assigned to gap 0. -/
namespace HardPetal.Sign
noncomputable section
variable {a b : ℕ} {p : Word} {L : Dual}

def Near (a b : ℕ) := a=0 ∧ b=1 ∨ a=1 ∧ b=0
def up (p : Word) := p.map (·+2)
def expand (v : Vec) : Vec := fun i => v (i-2)
def lower (v : Vec) : Vec := fun i => v (i+2)
def restrict (L : Dual) := carried L (fun i => i-2)

theorem eval (L : Dual) (v : Vec) : restrict L v=L (expand v) := rfl

theorem mask_up (p : Word) : mask (up p)=expand (mask p) := by
  funext i
  induction p with
  | nil => rfl
  | cons x p ih =>
    have k : test (x+2) i=test x (i-2) := by unfold test; split_ifs <;> first | rfl | omega
    change test (x+2) i*mask (up p) i=test x (i-2)*mask p (i-2)
    rw [k,ih]
    rfl

theorem mask_pair (h : Near a b) (p : Word) :
    mask (a::b::up p) = expand (mask p) - (delta 1 + delta 1) := by
  rw [mask_cons,mask_cons,mask_up]
  funext i
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,expand,delta]
  by_cases k : i=1
  · subst i
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [test,atZero]
  · have e : test a i * test b i=1 := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        unfold test <;> split_ifs <;> first | omega | simp
    rw [←mul_assoc,e,one_mul,ite_eq_right k,zero_add,sub_zero]

theorem mask_last (h : b≤1) (p : Word) :
    mask (b::up p) = -expand (mask p) + (delta 0 + delta 0) +
      (if b=1 then delta 1+delta 1 else 0) := by
  rw [mask_cons,mask_up]
  funext i
  rcases i with _|_|i
  · simp [test,expand,delta,atZero]
    split <;> simp [delta]
  · rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> norm_num [test,expand,delta,atZero]
  · have k : b < i+2 := by omega
    simp [test,k,delta]
    split <;> simp [delta]

theorem zero_middle (h : Near a b) (c : Clear L (a::b::up p)) : L (delta 1)=0 := by
  have z := (c [a,b] (up p) rfl).1 (by simp)
  have e := mask_pair h []
  change mask [a,b]=1-(delta 1+delta 1) at e
  rw [e,map_sub,c.one,map_add,zero_sub,neg_eq_zero] at z
  exact doubled z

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
end HardPetal.Sign
