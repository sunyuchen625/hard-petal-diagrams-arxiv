import SignInflate

namespace HardPetal.Sign
noncomputable section
variable {p : Word} {a b : ℕ} {L : Dual}

theorem down (h : Near a b) (o : p.length%2=1)
    (m : Marked (a::b::up p)) : Marked p := by
  obtain ⟨L,u,d,c⟩ := m
  have z := zero_middle h c
  have len : (a::b::up p).length=p.length+2 := by simp [up]
  refine ⟨restrict L,?_,?_,?_⟩
  · intro x y e
    exact u _ _ (fun i t => e (i-2) (by rw [len] at t; omega))
  · intro r
    apply d
    refine functional_zero ?_ z r
    have w := (c [a] (b::up p) rfl).2 (by simp [up]; omega)
    have v : L (expand (mask p))=0 := DFunLike.congr_fun r (mask p)
    have hb : b≤1 := by unfold Near at h; omega
    rw [mask_last hb,map_add,map_add,map_neg,v,map_add] at w
    apply doubled
    split at w <;> simpa [map_add,z] using w
  · intro x y e
    have k := c (a::b::up x) (up y) (by rw [e]; simp [up])
    simp only [eval]
    constructor
    · intro t
      have q := k.1 (by simp [up]; omega)
      simpa only [mask_pair h,map_sub,map_add,z,zero_add,sub_zero] using q
    · intro t
      simpa only [mask_up] using k.2 (by simpa [up] using t)

def extend (L : Dual) (p : Word) : Dual where
  toFun w := L (lower w)+53*L (mask p)*(w 0-w 2)
  map_add' x y := by
    change L (lower x + lower y) + 53*L (mask p)*((x 0+y 0)-(x 2+y 2))=_
    rw [map_add]
    ring
  map_smul' a x := by
    change L (a • lower x) + 53*L (mask p)*(a*x 0-a*x 2)=a*_
    rw [map_smul,smul_eq_mul]
    ring

theorem old (L : Dual) (p : Word) (v : Vec) : extend L p (expand v)=L v := by
  have e : lower (expand v)=v := by funext i; simp [lower,expand]
  change L (lower (expand v))+53*L (mask p)*(v 0-v 0)=L v
  rw [e,sub_self,mul_zero,add_zero]

theorem middle (L : Dual) (p : Word) : extend L p (delta 1)=0 := by
  have e : lower (delta 1)=0 := by funext i; simp [lower,delta]
  change L (lower (delta 1))+53*L (mask p)*(delta 1 0-delta 1 2)=0
  simp [e,delta]

theorem front (L : Dual) (p : Word) : extend L p (delta 0)=53*L (mask p) := by
  have e : lower (delta 0)=0 := by funext i; simp [lower,delta]
  change L (lower (delta 0))+53*L (mask p)*(delta 0 0-delta 0 2)=_
  simp [e,delta]

theorem final_row (L : Dual) (p : Word) (h : b≤1) :
    extend L p (mask (b::up p))=0 := by
  have e (x : F) : -(x)+(53*x+53*x)=0 := by
    rw [←two_mul,←mul_assoc,mul_comm (2:F),two,one_mul,neg_add_cancel]
  rw [mask_last h,map_add,map_add,map_neg,old,map_add,front,e]
  split <;> simp [middle]

end
end HardPetal.Sign
