import RoofSeparate

namespace HardPetal.Petal.Fill.Roof
open AmbientTriangle Vertical Warp Set Board PetalProjection
noncomputable section
variable {A B C X Y Z : V} {F U D E : Set V} {x y z r t : ℝ}

def cone (X : V) (U : Set V) := {p | ∃ A∈U, p∈arc X A}

theorem cone_mono (h : U⊆F) : cone X U⊆cone X F := by
  rintro p ⟨a,t,s⟩
  exact ⟨a,h t,s⟩

theorem avoids (g : Above X A B) (h : B∈arc X A) : B=A := by
  obtain ⟨a,b,c,u,v,w⟩ := g
  rcases X with ⟨i,j,k⟩
  rcases A with ⟨p,q,s⟩
  obtain ⟨r,l,d,rfl⟩ := interp.mp h
  rcases d.eq_or_lt with rfl|f
  · simp [blend]
  unfold shadow at u v w
  simp only [blend] at u v w
  exfalso
  linarith [mul_lt_mul_of_pos_left w (sub_pos.mpr f),mul_le_mul_of_nonneg_left v l]

theorem High.clear (g : High X U F) (a : A∈F) (h : A∈cone X U) : A∈U := by
  obtain ⟨B,t,u⟩ := h
  rwa [avoids (g _ t _ a) u]

theorem nearer (a : 0<r) (b : 0≤t) (k : t≤r)
    (g : (1-r) • X + r • A = (1-t) • X + t • B) : A∈arc X B := by
  have e : r • A = (r-t) • X + t • B := by
    rw [show r-t=(1-t)-(1-r) by ring,sub_smul]
    rw [sub_add_eq_add_sub,←g,add_sub_cancel_left]
  have i := congrArg (fun v : V => r⁻¹ • v) e
  simp only [inv_smul_smul₀ a.ne',smul_add,smul_smul] at i
  exact ⟨r⁻¹*(r-t),r⁻¹*t,mul_nonneg (by positivity) (sub_nonneg.mpr k),
    by positivity,by rw [←mul_add,sub_add_cancel,inv_mul_cancel₀ a.ne'],i.symm⟩

theorem High.rays (g : High X U U) (a : A∈U) (b : B∈U)
    (l : Y∈arc X A) (h : Y∈arc X B) : Y=X ∨ A=B := by
  rw [arc,segment_eq_image] at l h
  obtain ⟨r,⟨i,_⟩,rfl⟩ := l
  obtain ⟨t,⟨j,_⟩,e⟩ := h
  rcases i.eq_or_lt with f|i
  · left;rw [←f];simp
  right
  rcases le_total t r with u|u
  · exact avoids (g _ b _ a) (nearer i j u e.symm)
  exact (avoids (g _ a _ b) (nearer (i.trans_le u) i.le u e)).symm


theorem cone_triangle : convexTri A B X ⊆ cone X (arc A B) := by
  rintro p ⟨i,j,k,a,b,c,d,rfl⟩
  rcases (add_nonneg a b).eq_or_lt with h|h
  · have f : i=0 := by linarith
    have g : j=0 := by linarith
    have w : k=1 := by linarith
    rw [f,g,w,zero_smul,zero_smul,one_smul,zero_add,zero_add]
    exact ⟨_,left_mem_segment ..,left_mem_segment ..⟩
  let q : V := (i+j)⁻¹ • (i • A + j • B)
  have m : q∈arc A B := by
    refine ⟨(i+j)⁻¹*i,(i+j)⁻¹*j,by positivity,by positivity,?_,?_⟩
    · rw [←mul_add, inv_mul_cancel₀ h.ne']
    unfold q
    rw [smul_add,smul_smul,smul_smul]
  refine ⟨q,m,k,i+j,c,h.le,by linarith,?_⟩
  unfold q
  rw [smul_inv_smul₀ h.ne',add_comm]

theorem cone_turn : convexTri X B A ⊆ cone X (arc A B) := by
  rintro p ⟨i,j,k,a,b,c,d,rfl⟩
  exact cone_triangle ⟨k,j,i,c,b,a,by linarith,by ac_rfl⟩


end
end HardPetal.Petal.Fill.Roof
