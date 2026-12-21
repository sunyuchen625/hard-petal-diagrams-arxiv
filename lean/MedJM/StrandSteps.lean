import StrandLetters
import SpaceDoubling

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Grid Chords
variable {b : Bool} {m : ℕ} (l : Shape N D m b)

open Petal Space
def torus (D t : ℕ) (b : Bool) := if b then positive D t else reflection D '' positive D t

include l in
theorem larger_steps :
    IsPetalWord (stride N D) ∧
    Spherical (curve (stride N D)) (torus D (turns D m b) b) ∧
    Grid.read (stride N D)=power (Grid.delta D b) (turns D m b) := by
  refine ⟨l.word,realized (compact _) ((grid_curve l.word).symm.trans ?_),l.reading⟩
  have h := geometric l
  cases b
  · simpa only [torus,Bool.false_eq_true,↓reduceIte,reflect] using h
  · exact h

include l in
theorem barrier (a : 3≤D) (c : 2≤m) :
    Omega.Rigid (stride N D) ∧ ¬MedJM.AfterOne (stride N D) ∧
    ∀ q : Word, ∀ B, q.length<N → ReachableBounded B (stride N D) q → N+4≤B := by
  have u := l.bounds
  have e := l.eqn
  have w := Nat.mul_le_mul_left D c
  have g : 2*D≤N := by split at e <;> omega
  have no := stride_no_chord u.2.2.2.2.2.2.2 l.coprime.1 a g
  refine ⟨?_,fun k => no ((tests_iff l.word.1).mp
    ((MedJM.after_one l.word (by simp;omega)).mp k)),
    fun _ _ => stride_peak u.2.2.2.2.2.2.2 l.coprime.1 a g⟩
  intro q s z
  have h := (recut_iff_orbit l.word).mpr s
  have k := h.petal l.word
  have pull : ¬someChord q := fun o => no ((hasAtCut_one _).mp
    (recut_pull l.word h ((hasAtCut_one _).mpr o)))
  refine ⟨fun t => pull (unit_chord k t),?_⟩
  intro v
  obtain ⟨f,_,_,p,_⟩ := two_of_exchange k v
  exact pull ⟨_,cyclicEq_refl _,(single_iff _).mp ⟨f,p⟩⟩


/-- The upper bound on petal number, separated from the braid
realization and the proof of the height obstruction. -/
def KimBound (D : ℕ) := ∀ t, D<t → D.Coprime t → ∀ sign,
  ∃ p : Word, IsPetalWord p ∧ Spherical (torus D t sign) (curve p) ∧
    p.length≤2*t+1-2*(t/D)

include l in
theorem upper (hm : 2≤m) (kim : KimBound D) :
    ∃ p : Word, IsPetalWord p ∧ related (stride N D) p ∧ p.length≤N-2*(m-1) := by
  have s : ∃ p : Word, IsPetalWord p ∧ Spherical (torus D (turns D m b) b) (curve p) ∧
      p.length≤2*turns D m b+1-2*(turns D m b/D) := by
    have g := l.bounds
    have a := Nat.mul_le_mul_left D hm
    apply kim
    · unfold turns; split <;> omega
    · have dx := Nat.gcd_dvd_left D (turns D m b)
      have dy := Nat.gcd_dvd_right D (turns D m b)
      have t := Nat.dvd_trans dx (Nat.dvd_mul_right D m)
      apply Nat.dvd_one.mp
      generalize D.gcd (turns D m b) = u at t dy ⊢
      unfold turns at dy
      split at dy
      · have z := Nat.dvd_sub dy t
        rwa [show D*m+1-D*m=1 by omega] at z
      · have z := Nat.dvd_sub t dy
        rwa [show D*m-(D*m-1)=1 by omega] at z
  
  obtain ⟨p,v,t,h⟩ := s
  rw [l.formula] at h
  have j := (grid_curve l.word).symm.trans (geometric l)
  have u : IsCompact (torus D (turns D m b) b) := by
    obtain ⟨_,_,⟨p⟩⟩ := j
    have d : IsCompact (closure D (List.replicate (turns D m b) b)) := by
      rw [←p.finish]
      exact (compact _).image (slice p.H p.level 1).continuous
    cases b
    · simpa only [torus,Bool.false_eq_true,↓reduceIte,reflect] using d
    · exact d
  exact ⟨p,v,(larger_steps l).2.1.trans t (compact _) u (compact _),h⟩

include l in
theorem hard (h : 3≤D) (k : 2≤m) (kim : KimBound D) :
    Blocked (stride N D) ∧
    ∀ q, Least q → ∀ B, ReachableBounded B (stride N D) q → N+4≤B := by
  obtain ⟨p,w,t,a⟩ := upper l k kim
  have g := l.bounds
  have r : ∀ q, Least q → ∀ B, ReachableBounded B (stride N D) q → N+4≤B := by
    intro q z B m
    have y := z.2 _ w ((Space.path l.word m).symm.trans t)
    exact (barrier l h k).2.2 _ _ (by omega) m
  have z : ¬∃ q, Least q ∧ ReachableBounded (stride N D).length (stride N D) q := by
    rintro ⟨q,u,v⟩
    have := r _ u _ v
    rw [stride_length] at this
    omega
  exact ⟨⟨fun p => z ⟨_,p,.refl _ le_rfl⟩,z⟩,r⟩

end
end HardPetal.Strand
