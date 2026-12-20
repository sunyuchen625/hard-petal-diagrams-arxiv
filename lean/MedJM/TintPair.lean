import TintInflate

namespace HardPetal.Tint
open Sign (Near up)
noncomputable section
variable {p : Word} {a b : ℕ} {L : Dual} {d : Dye}

theorem down (h : Near a b) (o : p.length%2=1)
    (m : Marked d (a::b::up p)) : Marked d p := by
  obtain ⟨L,u,j,c⟩ := m
  have z := zero_middle h c
  have len : (a::b::up p).length=p.length+2 := by simp [up]
  refine ⟨restrict L,?_,?_,?_⟩
  · intro x y e
    exact u _ _ (fun i t => e (i-2) (by rw [len] at t; omega))
  · intro r
    apply j
    refine functional_zero ?_ z r
    have w := (c [a] (b::up p) rfl).2 (by simp [up]; omega)
    have v : L (expand (mask d p))=0 := DFunLike.congr_fun r (mask d p)
    have hb : b≤1 := by unfold Near at h; omega
    rw [mask_last d hb,map_add,map_add,map_smul,map_smul,map_smul,v,z,smul_zero,smul_zero,
      zero_add,add_zero,smul_eq_mul] at w
    exact (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr d.turn.neq.symm)
  · intro x y e
    have k := c (a::b::up x) (up y) (by rw [e]; simp [up])
    simp only [eval]
    constructor
    · intro t
      have q := k.1 (by simp [up]; omega)
      simpa only [mask_pair d h,map_add,map_smul,z,smul_zero,add_zero] using q
    · intro t
      simpa only [mask_up] using k.2 (by simpa [up] using t)

def alpha (d : Dye) := d.turn.u / (d.turn.u-1)

def extend (d : Dye) (L : Dual) (p : Word) : Dual where
  toFun w := L (lower w)+alpha d*L (mask d p)*(w 0-w 2)
  map_add' x y := by
    change L (lower x + lower y) + alpha d*L (mask d p)*((x 0+y 0)-(x 2+y 2))=_
    rw [map_add]
    ring
  map_smul' a x := by
    change L (a • lower x) + alpha d*L (mask d p)*(a*x 0-a*x 2)=a*_
    rw [map_smul,smul_eq_mul]
    ring

theorem old (d : Dye) (L : Dual) (p : Word) (v : Vec) : extend d L p (expand v)=L v := by
  have e : lower (expand v)=v := by funext i; simp [lower,expand]
  change L (lower (expand v))+alpha d*L (mask d p)*(v 0-v 0)=L v
  rw [e,sub_self,mul_zero,add_zero]

theorem middle (d : Dye) (L : Dual) (p : Word) : extend d L p (delta 1)=0 := by
  have e : lower (delta 1)=0 := by funext i; simp [lower,delta]
  change L (lower (delta 1))+alpha d*L (mask d p)*(delta 1 0-delta 1 2)=0
  simp [e,delta]

theorem front (d : Dye) (L : Dual) (p : Word) : extend d L p (delta 0)=alpha d*L (mask d p) := by
  have e : lower (delta 0)=0 := by funext i; simp [lower,delta]
  change L (lower (delta 0))+alpha d*L (mask d p)*(delta 0 0-delta 0 2)=_
  simp [e,delta]

theorem final_row (d : Dye) (L : Dual) (p : Word) (h : b≤1) :
    extend d L p (mask d.turn (b::up p))=0 := by
  have e : (d.turn.u-1)*alpha d=d.turn.u :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr d.turn.neq)
  rw [mask_last d h,map_add,map_add,map_smul,map_smul,map_smul,old,middle,front,
    smul_zero,add_zero,smul_eq_mul,smul_eq_mul,←mul_assoc,←neg_sub d.turn.u,
    neg_mul,e,neg_mul,add_neg_cancel]

end
end HardPetal.Tint
