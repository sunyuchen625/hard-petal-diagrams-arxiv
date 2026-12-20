import TintRows

namespace HardPetal.Tint
open Sign (endGap)
noncomputable section
variable {m w n : ℕ} {L : Dual} {r : Rule} {s : Word} {d : Dye}

def adjust (m w n : ℕ) (r : Rule) (v : Vec) := r.action m w n v-mid m w v

def transform (m w n : ℕ) (L : Dual) (r : Rule) : Dual where
  toFun v := L v+adjust m w n r v*L (delta (m+1))
  map_add' x y := by
    simp only [adjust,Rule.action,mid,outer,inner,Pi.add_apply,map_add]; ring
  map_smul' a x := by
    simp only [adjust,Rule.action,mid,outer,inner,Pi.smul_apply,map_smul,smul_eq_mul,
      RingHom.id_apply]; ring

theorem transform_uses (g : m+2≤w) (f : w+1<n) (u : Uses L n) :
    Uses (transform m w n L r) n := by
  intro x y e
  change L x+adjust m w n r x*L (delta (m+1))=L y+adjust m w n r y*L (delta (m+1))
  unfold adjust Rule.action outer inner mid
  rw [u x y e,e m (by omega),e (m+2) (by omega),e w (by omega),e (m+1) (by omega),
    e (w+1) f,e (endGap w n) (by unfold endGap; split <;> omega)]

theorem transform_ne (g : m+2≤w) (c : L≠0) : transform m w n L r≠0 := by
  intro h
  have e : adjust m w n r (delta (m+1))=r.a-1 := by
    have u : endGap w n≠m+1 := by unfold endGap; split <;> omega
    simp [adjust,Rule.action,inner,outer,mid,delta,u,show w≠m+1 by omega,show w≠m by omega]
  have k (v : Vec) : L v+adjust m w n r v*L (delta (m+1))=0 := DFunLike.congr_fun h v
  have t := k (delta (m+1))
  rw [e,sub_mul,one_mul,add_sub_cancel] at t
  have l := (mul_eq_zero.mp t).resolve_left r.ok
  apply c
  ext v
  simpa [l] using k v

theorem transform_row (g : m+2≤w) (b : L (delta (m+1))+L (delta (w+1))=0)
    (c : Changes m w n r d s) (e : L (mask d s)=0) :
    transform m w n L r (mask d (s.map (swapMW m w)))=0 := by
  let y := mask d (s.map (swapMW m w))
  let u := y (m+1)-mask d s (m+1)
  let v := y (w+1)-mask d s (w+1)
  have t : y-mask d s=u • delta (m+1)+v • delta (w+1) := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,delta]
    by_cases x : i=m+1
    · rw [ite_eq_left x,ite_eq_right (by omega : i≠w+1),mul_zero,add_zero,mul_one,x]
    by_cases y : i=w+1
    · rw [ite_eq_left y,ite_eq_right x,mul_zero,zero_add,mul_one,y]
    rw [ite_eq_right x,ite_eq_right y,mul_zero,mul_zero,zero_add]
    exact sub_eq_zero.mpr (unchanged d x y s)
  have a := congrArg L t
  rw [map_sub,e,sub_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    eq_neg_of_add_eq_zero_right b] at a
  change L y+adjust m w n r y*L (delta (m+1))=0
  change mid m w (mask d s)=r.action m w n y at c
  rw [a,adjust,←c]
  unfold mid u v
  ring

end
end HardPetal.Tint
