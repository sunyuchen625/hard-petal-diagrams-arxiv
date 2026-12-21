import PetalPlane

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

variable {u v : ℝ}

theorem index_unique (a : 0≤t) (b : t≤1) (c : 0≤v) (d : v≤1)
    (e : (2:ℝ)*i+t=2*j+v) : i=j ∧ t=v := by
  have w : i=j := by
    rcases lt_trichotomy i j with l|l|l
    · have g : (i:ℝ)+1≤j := by exact_mod_cast l
      linarith
    · exact l
    have g : (j:ℝ)+1≤ i := by exact_mod_cast l
    linarith
  subst j
  exact ⟨rfl,by linarith⟩

theorem left_neg (h : i<n) (k : 0<r) (t : ℝ) : (ray n (2*i) r t).2<0 := by
  rw [left_ray h]
  exact mul_neg_of_pos_of_neg k (sub_neg.mpr (by exact_mod_cast h))

theorem right_pos (h : i<n) (k : 0<r) (t : ℝ) : 0<(ray n (2*i+1) r t).2 := by
  rw [right_ray h]
  dsimp;positivity

theorem top_exclusive (h : i<2*n) (k : 0<r) (m : 0<u)
    (a : 0≤t) (b : t≤1) (c : 0≤v) (d : v≤1) :
    ray n i r t≠ray n (2*n) u v := by
  intro e
  have g := cap_low h k a b
  rw [e] at g;exact g.not_ge (cap_high _ m.le c d)

/-- Positive radial coordinates are unique even if the triangles
are extended to infinite sectors. -/
theorem radial (h : 1≤n) (p : i<2*n+1) (q : j<2*n+1) (k : 0<r) (m : 0<u)
    (a : 0≤t) (b : t≤1) (c : 0≤v) (d : v≤1)
    (e : ray n i r t=ray n j u v) : i=j ∧ r=u ∧ t=v := by
  rcases (show i≤2*n by omega).eq_or_lt with rfl|l
  · rcases (show j≤2*n by omega).eq_or_lt with rfl|g
    · rw [top_ray,top_ray,Prod.mk.injEq] at e
      obtain rfl := mul_right_cancel₀ (by positivity : (n:ℝ)/2≠0) e.1
      exact ⟨rfl,rfl,sub_left_inj.mp (mul_left_cancel₀ k.ne' e.2)⟩
    exact (top_exclusive g m k c d a b e.symm).elim
  rcases (show j≤2*n by omega).eq_or_lt with rfl|g
  · exact (top_exclusive l k m a b c d e).elim
  rcases parity p with rfl|⟨i,i',rfl|rfl⟩ <;> try omega
  all_goals rcases parity q with rfl|⟨j,j',rfl|rfl⟩ <;> try omega
  · rw [left_ray i',left_ray j',Prod.mk.injEq] at e
    have z := left_neg i' k t
    rw [left_ray i'] at z
    obtain ⟨e,f⟩ := e
    rw [←f] at e
    have w := mul_left_cancel₀ z.ne e
    obtain ⟨rfl,rfl⟩ := index_unique (i:=i) (j:=j) a b c d (by linarith)
    exact ⟨rfl,mul_right_cancel₀ (right_ne_zero_of_mul z.ne) f,rfl⟩
  · have g := left_neg i' k t
    rw [e] at g; exact (g.not_ge (right_pos j' m v).le).elim
  · have g := right_pos i' k t
    rw [e] at g; exact (g.not_ge (left_neg j' m v).le).elim
  rw [right_ray i',right_ray j',Prod.mk.injEq] at e
  obtain ⟨e,f⟩ := e
  rw [←f] at e
  have w := mul_left_cancel₀ (by positivity : r*(1+i)≠0) e
  obtain ⟨rfl,rfl⟩ := index_unique (i:=i) (j:=j) a b c d (by linarith)
  exact ⟨rfl,mul_right_cancel₀ (by positivity) f,rfl⟩

end
end HardPetal.Petal
