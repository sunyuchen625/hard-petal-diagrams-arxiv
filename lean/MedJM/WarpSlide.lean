import WarpClear

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

def Along (x y w : ℝ) := ∃ j≤N+1, x=g.c j ∧ ∃ t : ℝ, 0≤t ∧ t≤1 ∧
  y=blend t (low 0 j) (high N 0 j) ∧ w=blend t (low 1 j) (high N 1 j)

theorem length {d : ℝ} (u : d≤1) {j : ℕ} (a : j≤N+1) : low d j < high N d j := by
  have h := tick_nn j
  have e : tick j ≤ tick N+4 := by simpa using tick_mono a
  have t := tick_nn N
  unfold low high
  split <;> split <;> linarith

include g in
theorem nextRound {i : ℕ} (h : i≤1) {d : ℝ} (u : 0≤d) :
    high N d i < low d (i+N) := by
  have hN := g.big
  have a : 20≤tick N := by
    have := tick_mono hN
    norm_num [tick] at this ⊢
    exact this
  rw [high,low,ite_eq_left (by omega),ite_eq_right (by omega),tick_add]
  linarith

theorem along_order {x a b u v : ℝ} (l : g.Along x a b) (r : g.Along x u v) :
    (a≤u → b≤v) ∧ (a<u → b<v) := by
  obtain ⟨i,h,rfl,t,p,q,rfl,rfl⟩ := l
  obtain ⟨j,k,e,s,w,z,rfl,rfl⟩ := r
  have f := length (by norm_num : (0:ℝ)≤1) h
  have f' := length (le_refl (1:ℝ)) h
  have t₁ := length (by norm_num : (0:ℝ)≤1) k
  have t₂ := length (le_refl (1:ℝ)) k
  rcases (g.same _ _ h k).mp e with rfl|rfl|rfl
  · exact Gate.top_order f f'
  · have m := (hi f'.le q).trans_lt ((g.nextRound (show i≤1 by omega)
      (zero_le_one)).trans_le (lo t₂.le w))
    exact ⟨fun _ => m.le,fun _ => m⟩
  · have m := (hi t₁.le z).trans_lt ((g.nextRound (show j≤1 by omega)
      (le_refl 0)).trans_le (lo f.le p))
    exact ⟨fun e => (m.not_ge e).elim,fun e => (m.not_ge e.le).elim⟩

def Offset (a b x z d : ℝ) := |d|≤1 ∧
  ((z=0 ∧ ∃ r, x=blend r a b ∧ d=r-1/2) ∨
    (0<z ∧ (x=a ∧ d=-(1+z)/2 ∨ x=b ∧ d=(1+z)/2)))

theorem Offset.unique {a b x z d f : ℝ} (e : a≠b) (u : Offset a b x z d)
    (v : Offset a b x z f) : d=f := by
  by_cases w : z=0
  · subst z
    obtain ⟨r,t,rfl⟩ := u.2.resolve_right (by simp) |>.2
    obtain ⟨s,k,rfl⟩ := v.2.resolve_right (by simp) |>.2
    have eq : (r-s)*(a-b)=0 := by unfold blend at *;linarith
    rw [sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr e))]
  · unfold Offset at *
    grind

def Slant (x z y w : ℝ) :=
  (z<1 → ∃ i<N, y=tick i ∧ Offset (g.c i) (g.c (i+2)) x z (w-y)) ∧
  (z=1 → g.Along x y w) ∧ (1<z → w=y)

theorem slant_safe : Safe g.Slant := by
  intro x z y u v w l r
  rcases lt_trichotomy z 1 with h|h|h
  · obtain ⟨i,a,rfl,e⟩ := l.1 h
    obtain ⟨j,b,rfl,k⟩ := r.1 h
    have m := abs_le.mp e.1
    have t := abs_le.mp k.1
    rcases lt_trichotomy i j with s|s|s
    · have := tick_lt s
      constructor <;> intro _ <;> linarith
    · subst j
      have := e.unique (g.distinct a).2.2 k
      constructor <;> intro _ <;> linarith
    · have := tick_lt s
      constructor <;> intro _ <;> linarith
  · exact g.along_order (l.2.1 h) (r.2.1 h)
  · rw [l.2.2 h,r.2.2 h]; exact ⟨id,id⟩

end Loom

end
end HardPetal.Warp
