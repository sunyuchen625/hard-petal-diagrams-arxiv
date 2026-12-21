import PetalShadow

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

theorem start_at (n i : ℕ) (y : Labels) : apex n (y i) ∈ petal n y i :=
  .inl (.inl (left_mem_segment ..))

theorem end_at (n i : ℕ) (y : Labels) : apex n (y (i+1)) ∈ petal n y i :=
  .inr (left_mem_segment ..)

theorem projected (n : ℕ) (v : ℝ) : proj n (apex n v)=0 := by
  ext <;> simp [proj,apex]

theorem crossing_points (h : 1≤n) (l : i<2*n+1) (y : Labels) (p : V) :
    p∈petal n y i ∧ proj n p=0 ↔ p=apex n (y i) ∨ p=apex n (y (i+1)) := by
  constructor
  · rintro ⟨g,e⟩
    obtain ⟨r,t,⟨a,_,_,_,d⟩,k,b⟩ := (on_petal ..).mp g
    have m : r=0 := by
      rcases a.eq_or_lt with rfl|r'
      · rfl
      exact (ray_ne h l r' t (k.symm.trans e)).elim
    have z : p=apex n (p.2.1) := by
      obtain ⟨u,w,v⟩ := p
      change (v,u-n)=(0,0) at e
      simp only [Prod.mk.injEq,sub_eq_zero] at e
      rw [e.1,e.2];rfl
    rcases d with rfl|rfl|rfl
    · exact .inl (z.trans (by rw [b];simp [blend]))
    · norm_num at m
    exact .inr (z.trans (by rw [b];simp [blend]))
  rintro (rfl|rfl)
  · exact ⟨start_at ..,projected ..⟩
  exact ⟨end_at ..,projected ..⟩

theorem center (h : 1≤n) (s : Row (2*n+1) y) :
    {p ∈ display n y | proj n p=0} =
      Set.range (fun i : Fin (2*n+1) => apex n (y i)) := by
  ext p
  simp only [mem_ofPred_eq,display,slots,mem_iUnion,mem_Iio,mem_range]
  constructor
  · rintro ⟨⟨i,l,b⟩,e⟩
    rcases (crossing_points h l y p).mp ⟨b,e⟩ with rfl|rfl
    · exact ⟨⟨i,l⟩,rfl⟩
    exact ⟨⟨_,Nat.mod_lt (i+1) (by omega : 0<2*n+1)⟩,by dsimp; rw [←indices l s]⟩
  rintro ⟨i,rfl⟩
  exact ⟨⟨_,i.isLt,start_at ..⟩,projected ..⟩

theorem distinct_slopes (p : i<2*n+1) (q : j<2*n+1) (e : slope n (i+1)=slope n (j+1)) :
    i=j := by
  simp only [slope,sub_right_inj,Nat.cast_inj] at e
  rcases (show i+1≤2*n+1 from p).eq_or_lt with a|a <;>
    rcases (show j+1≤2*n+1 from q).eq_or_lt with b|b <;>
    first | omega | (rw [a,Nat.mod_self,Nat.mod_eq_of_lt b] at e;omega) |
      (rw [b,Nat.mod_self,Nat.mod_eq_of_lt a] at e;omega) |
      (rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at e;omega)

end
end HardPetal.Petal
