import StrandMirror

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

/-! In the (y,x) diagram depth is −z. A crossing is located by
the label of the stationary strand, counted from the bottom. -/
def size (D : ℕ) : ℝ := ↑(D-1)
def moment (D : ℕ) (j : ℕ) : ℝ := (size D-1-2*j)/(2*size D+1)
def track (j : ℕ) (u : ℝ) : ℝ := j+(u+1)/2
def highX (D : ℕ) (u : ℝ) := size D*(1/2-u)

theorem denom (D : ℕ) : 0<2*size D+1 := by unfold size;positivity

theorem mark (h : j<D-1) :
    -1/2<moment D j ∧ moment D j<1/2 := by
  have u : (j:ℝ)+1≤size D := by unfold size;exact_mod_cast Nat.succ_le_of_lt h
  rw [moment,lt_div_iff₀ (denom D),div_lt_iff₀ (denom D)]
  have : (0:ℝ)≤j := by positivity
  constructor <;> linarith

theorem earlier_crossing (D : ℕ) (h : i<j) : moment D j<moment D i := by
  rw [moment,moment,div_lt_div_iff_of_pos_right (denom D)]
  have : (i:ℝ)<j := by exact_mod_cast h
  linarith

theorem transverse (D j : ℕ) (u : ℝ) :
    highX D u-track j u=(2*size D+1)/2*(moment D j-u) := by
  have e : moment D j*(2*size D+1)=size D-1-2*j :=
    div_mul_cancel₀ _ (denom D).ne'
  unfold highX track
  linarith

theorem unique_time (D j : ℕ) (u : ℝ) :
    highX D u=track j u ↔ u=moment D j := by
  rw [←sub_eq_zero,transverse,mul_eq_zero,or_iff_right (by have := denom D;linarith),
    sub_eq_zero,eq_comm]

variable {x y z t w : ℝ}

theorem side_set : (x,y,z)∈side t true j ↔
    -1≤y-t ∧ y-t≤1 ∧ x=track j (y-t) ∧ z=1 := by
  simp only [side,ite_true,add_zero,interp,stay,Prod.mk.injEq]
  constructor
  · rintro ⟨r,l,u,rfl,rfl,rfl⟩
    refine ⟨?_,?_,?_,rfl⟩ <;> unfold blend <;> first | linarith | unfold track;ring
  rintro ⟨l,u,rfl,rfl⟩
  refine ⟨(y-t+1)/2,by linarith,by linarith,?_,?_,rfl⟩ <;> simp only [blend,track] <;> ring

theorem sides_disjoint (h : (x,y,z)∈side t true i) (p : (x,y,w)∈side t true j) :
    i=j ∧ z=w := by
  obtain ⟨_,_,a,rfl⟩ := side_set.mp h
  obtain ⟨_,_,b,rfl⟩ := side_set.mp p
  have := a.symm.trans b
  simp [track] at this
  exact ⟨this,rfl⟩

end
end HardPetal.Strand
