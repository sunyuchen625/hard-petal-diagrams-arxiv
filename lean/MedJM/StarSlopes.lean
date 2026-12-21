import StarChart

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

variable {m : Axes} {L R : ℕ → Petal.Plane}

def scaled (m : Axes) (L : ℕ → Petal.Plane) (i : ℕ) := m.act (signed L i)
def slopeOf (P : Petal.Plane) : ℝ := P.1/P.2
def slopes (m : Axes) (n : ℕ) (L : ℕ → Petal.Plane) (i : ℕ) :=
  slopeOf (scaled m L (i%(2*n+1)))

theorem scaled_slope (u : i<2*n+1) :
    slopes m n L i = slopeOf (scaled m L i) := by rw [slopes,Nat.mod_eq_of_lt u]

theorem Fits.order (h : Fits m n L) (p : Increasing n L) :
    Pencil n (slopes m n L) := by
  refine ⟨fun i j a b => ?_,by simp [slopes]⟩
  have x := h i (by omega)
  have y := h j (by omega)
  have w := p i j a (by omega)
  rw [←m.det] at w
  rw [scaled_slope (by omega : j<2*n+1),scaled_slope (by omega : i<2*n+1)]
  unfold slopeOf scaled
  rw [←neg_div_neg_eq,←neg_div_neg_eq (m.act (signed L i)).1,
    div_lt_div_iff₀ (neg_pos.mpr y) (neg_pos.mpr x),neg_mul_neg,neg_mul_neg]
  exact sub_pos.mp w

theorem sign_ne (i : ℕ) : sign i≠0 := by unfold sign;split <;> norm_num

theorem Fits.out_slope (h : Fits m n L) (a : i<2*n+1) :
    (m.act (L i)).1=(m.act (L i)).2*slopes m n L i := by
  have k := h i a
  apply mul_left_cancel₀ (sign_ne i)
  have t : (scaled m L i).1=(scaled m L i).2*slopes m n L i := by
    rw [scaled_slope a,slopeOf,scaled,mul_div_cancel₀ _ k.ne]
  simpa [scaled,signed,m.mul,mul_assoc] using t

theorem Fits.in_slope (h : Fits m n L) (w : Neighbors n L R) (a : i<2*n+1) :
    (m.act (R i)).1=(m.act (R i)).2*slopes m n L (i+1) := by
  obtain ⟨c,_,q⟩ := w.opposite i a
  rw [q,m.mul]
  have z := h.out_slope (Nat.mod_lt (i+1) (by omega : 0<2*n+1))
  simpa only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_assoc,slopes,Nat.mod_mod]
    using congrArg (fun t => -c*t) z

theorem left_sign (l : i<2*n+1) : sign i*((fan n).a i-n)<0 := by
  rcases Petal.parity l with rfl|⟨j,k,rfl|rfl⟩
  · rw [(axis_top n).1,show sign (2*n)=1 by simp [sign]];linarith
  · rw [(axis_even k).1,show sign (2*j)=1 by simp [sign]]
    have : (j:ℝ)<n := by exact_mod_cast k
    linarith
  rw [(axis_odd k).1,flip_sign,show sign (2*j)=1 by simp [sign]]
  linarith [Nat.cast_nonneg (α:=ℝ) j]


theorem Fits.out_pos (h : Fits m n L) (a : i<2*n+1) :
    0 < (m.act (L i)).2 / ((fan n).a i-n) := by
  have k := h i a
  rw [signed,m.mul,Prod.smul_snd,smul_eq_mul] at k
  rw [←mul_div_mul_left _ _ (sign_ne i)]
  exact div_pos_of_neg_of_neg k (left_sign a)

theorem Fits.in_pos (h : Fits m n L) (w : Neighbors n L R) (s : 1≤n) (a : i<2*n+1) :
    0 < (m.act (R i)).2 / ((fan n).b i-n) := by
  obtain ⟨c,z,e⟩ := w.opposite i a
  have k := h.out_pos (Nat.mod_lt (i+1) (by omega : 0<2*n+1))
  have b : (fan n).a ((i+1)%(2*n+1))=(fan n).a (i+1) := by
    rcases (show i+1≤2*n+1 by omega).eq_or_lt with l|l
    · rw [l,Nat.mod_self,seam_a s]
    rw [Nat.mod_eq_of_lt l]
  rw [b] at k
  rw [e,m.mul,Prod.smul_snd,smul_eq_mul]
  rcases alternates s a with ⟨u,v⟩|⟨u,v⟩
  · have x := (div_pos_iff_of_pos_right (sub_pos.mpr v)).mp k
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos z) x) (sub_neg.mpr u)
  have x : (m.act (L ((i+1)%(2*n+1)))).2<0 := by
    rcases div_pos_iff.mp k with f|f
    · exact ((sub_neg.mpr u).not_ge f.2.le).elim
    exact f.1
  exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos z) x) (sub_pos.mpr v)


end
end HardPetal.Petal.Fill.Star
