import AffineMaps

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

variable {R : Type} [Field R] {z : ℕ → Aff R}

theorem rotation (f : Legal w n) (l : law n w z) (d : ℕ) :
    fixed n z (rotate R d) ↔ (z 0).slope^d=1 := by
  constructor
  · rintro ⟨x,h⟩
    have u : (z 0).slope^d*x=x := h 0 (by omega)
    exact mul_right_cancel (u.trans (one_mul x).symm)
  intro r
  refine ⟨1,?_⟩
  intro i k
  change (z i).slope^d*1=1
  rw [show (z i).slope=(z 0).slope from uniform f slope l k,r,mul_one]

theorem one_impossible (h : ((z 0).slope)^e≠1) : ((z 0).slope:R)≠1 := by
  intro a
  exact h (by rw [show (z 0).slope=1 from Units.ext a,one_pow])

theorem point (f : Legal w n) (l : law n w z) (h : (z 0).slope^e≠1) :
    fixed n z (affine R) ↔ ∀ i<N n, (z i).offset=(z 0).offset := by
  constructor
  · rintro ⟨x,u⟩ i k
    have r : ((z i).slope:R)*x+(z i).offset=x := u i k
    have s : ((z 0).slope:R)*x+(z 0).offset=x := u 0 (by omega)
    rw [show (z i).slope=(z 0).slope from uniform f slope l k] at r
    exact add_left_cancel (r.trans s.symm)
  intro u
  let x := (z 0).offset / (1-((z 0).slope:R))
  have k : 1-((z 0).slope:R)≠0 := sub_ne_zero.mpr (one_impossible h).symm
  have b : x*(1-((z 0).slope:R))=(z 0).offset := div_mul_cancel₀ _ k
  refine ⟨x,?_⟩
  intro i g
  change ((z i).slope:R)*x+(z i).offset=x
  rw [show (z i).slope=(z 0).slope from uniform f slope l g,u i g,←b]
  ring

def distinguish (R : Type) [Field R] (d e : ℕ) (w : Word) :=
  passes (test R d e) (Petal.curve w)

theorem detects (f : Legal w n) (R : Type) [Field R] (d e : ℕ) :
    distinguish R d e w ↔ ∃ z : ℕ → Aff R, law n w z ∧ (z 0).slope^d=1 ∧
      (z 0).slope^e≠1 ∧ ∃ i<N n, (z i).offset≠(z 0).offset := by
  rw [distinguish,equations f]
  refine exists_congr fun z => and_congr_right fun l => ?_
  simp only [test,rotation f l,ne_eq]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  rw [point f l h];push Not; rfl

theorem equivalent (h : Warp.Iso (Petal.curve w) (Petal.curve w')) :
    distinguish R d e w ↔ distinguish R d e w' := ambient _ h

end
end HardPetal.AffineTest
