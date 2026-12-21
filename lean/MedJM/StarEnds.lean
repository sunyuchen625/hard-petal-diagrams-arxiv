import StarRaw

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

namespace Raw
variable (p : Raw n K) {m : Axes}

theorem left_eq (k : Fits m n p.L) (u : i<2*n+1) :
    (p.germs k).out i 0=m.chart n p.center (p.left i) := by
  have f : p.reach m i 0=(m.act (p.L i)).2 / ((fan n).a i-n) := by simp [reach]
  have s : p.reach m i 0*((fan n).a i-n)=(m.act (p.L i)).2 := by
    rw [f,div_mul_cancel₀ _ (sub_ne_zero.mpr (Germs.a_ne u))]
  have a := (p.reach_pos k i u 0 (.inl rfl)).ne'
  rw [m.apply]
  change _ = ((n:ℝ)+(m.act (p.L i)).2,(p.left i).2.1,(m.act (p.L i)).1)
  simp only [Germs.out,Germs.point,germs,polar,blend,ite_true,sub_zero,one_mul,
    zero_mul,add_zero,mul_div_cancel₀ _ a,s,add_sub_cancel,Prod.mk.injEq]
  rw [←mul_assoc,s,k.out_slope u]
  simp

theorem right_eq (k : Fits m n p.L) (u : i<2*n+1) :
    (p.germs k).out i 1=m.chart n p.center (p.right i) := by
  have g : (fan n).b i≠n := by
    rcases alternates p.count u with h|h
    · exact h.1.ne
    exact h.2.ne'
  have f : p.reach m i 1=(m.act (p.R i)).2 / ((fan n).b i-n) := by simp [reach]
  have s : p.reach m i 1*((fan n).b i-n)=(m.act (p.R i)).2 := by
    rw [f,div_mul_cancel₀ _ (sub_ne_zero.mpr g)]
  have a := (p.reach_pos k i u 1 (.inr rfl)).ne'
  rw [m.apply]
  change _ = ((n:ℝ)+(m.act (p.R i)).2,(p.right i).2.1,(m.act (p.R i)).1)
  simp only [Germs.out,Germs.point,germs,polar,blend,one_ne_zero,ite_false,sub_self,one_mul,
    zero_mul,zero_add,mul_div_cancel₀ _ a,s,add_sub_cancel,Prod.mk.injEq]
  rw [←mul_assoc,s,k.in_slope p.local_order u]
  simp

theorem top (n : ℕ) (O : Petal.Plane) (m : Axes) (h : ℝ) :
    m.chart n O (over O h)=apex n h := by
  simp [m.apply,over,view,Axes.act,apex]

end Raw

end
end HardPetal.Petal.Fill.Star
