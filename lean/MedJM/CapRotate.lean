import CapSlopes

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {d e : Labels} {u v x z : ℝ}

theorem on_line (p : Pencil n d) (q : Pencil n e) (h : 1≤n)
    (g : i≤2*n+1) (x : ℝ) :
    relation n d e x ((x-n)*d i) ((x-n)*e i) := by
  left
  rcases lt_trichotomy i (2*n) with l|rfl|l
  · exact ⟨i,l,0,left_mem_Icc.mpr zero_le_one,by simp [betweenSlopes,blend]⟩
  · exact ⟨2*n-1,by omega,1,right_mem_Icc.mpr zero_le_one,
      by simp [betweenSlopes,blend,show 2*n-1+1=2*n by omega]⟩
  exact ⟨0,by omega,0,left_mem_Icc.mpr zero_le_one,
    by rw [show i=2*n+1 by omega,p.seam,q.seam];simp [betweenSlopes,blend]⟩

theorem along (p : Pencil n d) (q : Pencil n e) (h : 1≤n)
    (g : i≤2*n+1) (x y u : ℝ) :
    Wires .Z (fun x _ z v => relation n d e x z v)
      (arc (apex n y) (x,u,(x-n)*d i)) (arc (apex n y) (x,u,(x-n)*e i)) := by
  apply Wires.Z
  intro t _ _
  have f (a : ℝ) : blend t 0 ((x-n)*a)=(blend t n x-n)*a := by unfold blend;ring
  rw [f,f];exact on_line p q h g _

theorem around (p : Pencil n d) (q : Pencil n e) (h : 1≤n)
    (g : i<2*n+1) (f : Paint) :
    Wires .Z (fun x _ z v => relation n d e x z v) (beam n d f i) (beam n e f i) := by
  apply Wires.Z
  intro t a b
  rcases (show i≤2*n by omega).eq_or_lt with rfl|l
  · rw [(axis_top n).1,(axis_top n).2,p.seam,q.seam]
    rcases a.eq_or_lt with rfl|lo
    · simp only [blend,sub_zero,one_mul,zero_mul,add_zero]
      exact on_line p q h (by omega : 2*n≤2*n+1) _
    rcases b.eq_or_lt with rfl|hi
    · simp only [blend,sub_self,zero_mul,one_mul,zero_add]
      exact on_line p q h (by omega : 0≤2*n+1) _
    right
    exact ⟨t,⟨lo,hi⟩,by unfold blend;ring,
      by unfold crest blend;ring,by unfold crest blend;ring⟩
  have c : (fan n).b i=(fan n).a i := by simp [fan,leftX,rightX,l.ne]
  rw [c,stay]
  exact .inl ⟨i,l,t,⟨a,b⟩,by unfold betweenSlopes blend;ring,by unfold betweenSlopes blend;ring⟩

theorem rotate (p : Pencil n d) (q : Pencil n e) (h : 1≤n) (f : Paint) :
    Iso (sketch n d f) (sketch n e f) := by
  refine Wires.iso (d:=.Z) ?_ (relation_safe p q)
  apply Wires.join
  · apply Wires.finite (finite_Iio _)
    intro i k
    change i<2*n+1 at k
    exact (along p q h k.le _ _ _).join (along p q h k _ _ _)
  exact Wires.finite (finite_Iio _) (fun _ k => around p q h k f)

end
end HardPetal.Petal.Fill
