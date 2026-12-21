import StrandWrap

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

def Along (x y w : ℝ) := ∃ j<N+D, x=g.c j ∧ ∃ t : ℝ, 0≤t ∧ t≤1 ∧
  y=blend t (low D 0 j) (high N 0 j) ∧ w=blend t (low D 1 j) (high N 1 j)

include g in
theorem length {d : ℝ} (u : d≤1) (a : j<N+D) : low D d j < high N d j := by
  have t := g.count
  have k := g.less
  unfold low high Loom.high
  split <;> split
  · linarith [tick_nn j]
  · omega
  · linarith [tick_lt (show j-D<j by omega)]
  linarith [tick_lt (show j-D<N by omega)]

include g in
theorem nextRound (h : i<D) {d : ℝ} (u : 0≤d) :
    high N d i < low D d (i+N) := by
  have hN := g.less
  rw [high,Loom.high,low,ite_eq_left (by omega),ite_eq_right (by omega)]
  linarith [tick_lt (show i< i+N-D by omega)]

theorem along_order {x a b u v : ℝ} (l : g.Along x a b) (r : g.Along x u v) :
    (a≤u → b≤v) ∧ (a<u → b<v) := by
  obtain ⟨i,h,rfl,t,p,q,rfl,rfl⟩ := l
  obtain ⟨j,k,e,s,w,z,rfl,rfl⟩ := r
  have f := g.length (by norm_num : (0:ℝ)≤1) h
  have f' := g.length (le_refl (1:ℝ)) h
  have t₁ := g.length (by norm_num : (0:ℝ)≤1) k
  have t₂ := g.length (le_refl (1:ℝ)) k
  rcases (g.same _ _ h k).mp e with rfl|rfl|rfl
  · exact Gate.top_order f f'
  · have m := (hi f'.le q).trans_lt ((g.nextRound (show i<D by omega)
      (zero_le_one)).trans_le (lo t₂.le w))
    exact ⟨fun _ => m.le,fun _ => m⟩
  · have m := (hi t₁.le z).trans_lt ((g.nextRound (show j<D by omega)
      (le_refl 0)).trans_le (lo f.le p))
    exact ⟨fun e => (m.not_ge e).elim,fun e => (m.not_ge e.le).elim⟩

def Slant (x z y w : ℝ) :=
  (z<1 → ∃ i<N, y=tick i ∧ Loom.Offset (g.c i) (g.c (i+D)) x z (w-y)) ∧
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
      have := e.unique (g.distinct a) k
      constructor <;> intro _ <;> linarith
    · have := tick_lt s
      constructor <;> intro _ <;> linarith
  · exact g.along_order (l.2.1 h) (r.2.1 h)
  · rw [l.2.2 h,r.2.2 h]; exact ⟨id,id⟩


end Web

end
end HardPetal.Strand
