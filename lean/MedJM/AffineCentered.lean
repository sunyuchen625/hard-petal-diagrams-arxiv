import AffineCriterion

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

variable {R : Type} [Field R] {z : ℕ → Aff R}

def center (t : Aff R) : Aff R →* Aff R where
  toFun g := ⟨g.slope,((t.slope:R)-1)*g.offset-((g.slope:R)-1)*t.offset⟩
  map_one' := by
    change Aff.mk (1:Rˣ) (((t.slope:R)-1)*0-((↑(1:Rˣ):R)-1)*t.offset) = Aff.mk 1 0
    simp
  map_mul' g h := by
    apply Aff.ext
    · rfl
    change ((t.slope:R)-1)*((g.slope:R)*h.offset+g.offset)-
      ((↑(g.slope*h.slope):R)-1)*t.offset =
      (g.slope:R)*(((t.slope:R)-1)*h.offset-((h.slope:R)-1)*t.offset)+
        (((t.slope:R)-1)*g.offset-((g.slope:R)-1)*t.offset)
    rw [Units.val_mul];ring

theorem project {H' : Type} [Group H'] (m : G →* H') (b k : ℕ) :
    m (run n w a b k)=run n w (m ∘ a) b k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run,run,map_mul,ih]
    simp only [step,enter,leave,mark,map_mul,map_inv,Function.comp_apply]
    split_ifs <;> simp

theorem center_solution (f : Legal w n) (l : law n w z) (h : (z 0).slope^e≠1)
    (y : ∃ i<N n, (z i).offset≠(z 0).offset) :
    ∃ u : ℕ → Aff R, law n w u ∧ (u 0).offset=0 ∧ (u 0).slope=(z 0).slope ∧
      ∃ i<N n, (u i).offset≠0 := by
  refine ⟨center (z 0) ∘ z,?_,sub_self _,rfl,?_⟩
  · intro b g k
    rw [←project,l b g k,map_one]
  obtain ⟨i,k,r⟩ := y
  refine ⟨i,k,?_⟩
  change ((z 0).slope.val-1)*(z i).offset-((z i).slope.val-1)*(z 0).offset≠0
  rw [show (z i).slope=(z 0).slope from uniform f slope l k,←mul_sub]
  exact mul_ne_zero (sub_ne_zero.mpr (one_impossible h)) (sub_ne_zero.mpr r)

end
end HardPetal.AffineTest
