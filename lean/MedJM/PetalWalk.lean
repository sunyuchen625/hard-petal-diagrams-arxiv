import PetalTime

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

theorem visit_continuous (n : ℕ) (y : Labels) (i : ℕ) :
    Continuous (visit n y i) := by
  unfold visit ray tip Fan.outerX Fan.outerZ portion peak blend
  fun_prop

def enter : Period := ⟨0,le_rfl,by norm_num⟩
def leave : Period := ⟨3,by norm_num,le_rfl⟩

theorem endpoints (n : ℕ) (y : Labels) (i : ℕ) :
    visit n y i enter=apex n (y i) ∧ visit n y i leave=apex n (y (i+1)) := by
  norm_num [visit,enter,leave,peak,portion,ray,apex,blend]

theorem by_height (h : 1≤n) (s : Row (2*n+1) y) (l : i<2*n+1) :
    Topology.IsClosedEmbedding (visit n y i) := by
  apply (visit_continuous ..).isClosedEmbedding
  intro u v g
  have b : portion u=portion v :=
    uniq_blend (neighbor (by omega) s l) (congrArg (fun p : V => p.2.1) g)
  have d := congrArg (proj n) g
  rw [times,times,b] at d
  have a : peak u=peak v := by
    have z : ray n i (peak u-peak v) (portion v)=0 := by
      ext <;> simp only [ray,sub_mul] at *
      · exact sub_eq_zero.mpr (congrArg Prod.fst d)
      exact sub_eq_zero.mpr (congrArg Prod.snd d)
    rcases lt_trichotomy (peak u) (peak v) with c|c|c
    · have m : ray n i (peak v-peak u) (portion v)=0 := by
        rw [show peak v-peak u= -(peak u-peak v) by ring]
        simp only [ray,neg_mul,Prod.mk.injEq] at *
        exact Prod.ext (neg_eq_zero.mpr (congrArg Prod.fst z)) (neg_eq_zero.mpr (congrArg Prod.snd z))
      exact (ray_ne h l (sub_pos.mpr c) _ m).elim
    · exact c
    exact (ray_ne h l (sub_pos.mpr c) _ z).elim
  apply Subtype.ext
  exact (clock u.2.1 u.2.2).2.symm.trans (by rw [a,b];exact (clock v.2.1 v.2.2).2)

end
end HardPetal.Petal
