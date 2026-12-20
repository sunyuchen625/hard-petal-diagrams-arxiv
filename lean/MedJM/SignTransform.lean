import SignChange

namespace HardPetal.Sign
noncomputable section
variable {m w n : ℕ} {L : Dual} {z : F} {s : Word}

/-- The rank-one correction is invertible even over the coefficient
ring. Its own coefficient is unchanged by the correction. -/
def transform (m w n : ℕ) (L : Dual) (z : F) : Dual where
  toFun v := L v-z*boundary m w n v*L (delta (m+1))
  map_add' x y := by
    simp only [boundary,Pi.add_apply,map_add]; ring
  map_smul' a x := by
    simp only [boundary,Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply]; ring

theorem transform_uses (g : m+2≤w) (f : w+1<n) (u : Uses L n) :
    Uses (transform m w n L z) n := by
  intro x y e
  change L x-z*boundary m w n x*L (delta (m+1))=L y-z*boundary m w n y*L (delta (m+1))
  unfold boundary
  rw [u x y e,e m (by omega),e (m+2) (by omega),e w (by omega),
    e (endGap w n) (by unfold endGap; split <;> omega)]

theorem transform_ne (g : m+2≤w) (c : L≠0) : transform m w n L z≠0 := by
  intro d
  have e : boundary m w n (delta (m+1))=0 := by
    have h : endGap w n≠m+1 := by unfold endGap; split <;> omega
    simp [boundary,delta,h,show w≠m+1 by omega]
  have k (v : Vec) : L v-z*boundary m w n v*L (delta (m+1))=0 :=
    DFunLike.congr_fun d v
  have t := k (delta (m+1))
  rw [e,mul_zero,zero_mul,sub_zero] at t
  apply c
  ext v
  simpa [t] using k v

theorem transform_row (g : m+2≤w) (b : L (delta (m+1))+L (delta (w+1))=0)
    (c : Changes m w n z s) (e : L (mask s)=0) :
    transform m w n L z (mask (s.map (swapMW m w)))=0 := by
  let r := mask (s.map (swapMW m w))
  let u := r (m+1)-mask s (m+1)
  let v := r (w+1)-mask s (w+1)
  have t : r-mask s=u • delta (m+1)+v • delta (w+1) := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,delta]
    by_cases x : i=m+1
    · rw [ite_eq_left x,ite_eq_right (by omega : i≠w+1),mul_zero,add_zero,mul_one,x]
    by_cases y : i=w+1
    · rw [ite_eq_left y,ite_eq_right x,mul_zero,zero_add,mul_one,y]
    rw [ite_eq_right x,ite_eq_right y,mul_zero,mul_zero,zero_add]
    exact sub_eq_zero.mpr (unchanged g x y s)
  have a := congrArg L t
  rw [map_sub,e,sub_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    eq_neg_of_add_eq_zero_right b] at a
  change L r-z*boundary m w n r*L (delta (m+1))=0
  change u-v=z*boundary m w n r at c
  rw [a,←c]; ring

end
end HardPetal.Sign
