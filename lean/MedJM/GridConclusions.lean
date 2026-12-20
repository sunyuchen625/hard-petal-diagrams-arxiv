import GridClosure

namespace HardPetal.Grid
open Chords MedJM

/-- Standard positive torus word or its crossingwise mirror. -/
def standard (s t : Nat) (b : Bool) :=
  power (if b then delta s true else mirror (delta s true)) t

variable {N s m : Nat} {b : Bool} {K G : Type*} [Group G]

theorem Shape.braid (h : Shape N s m b) {g : Nat → G} (a : Artin s g) :
    (wraps (stride N s)).length=s ∧
      ∃ z : G, z*eval g (read (stride N s)) =
        eval g (standard s (turns s m b) b)*z := by
  refine ⟨h.cut.length_eq.trans List.length_range',?_⟩
  rw [h.reading,standard]
  cases b
  · exact ⟨_,a.reverse_power h.strands _⟩
  · exact ⟨1,by simp⟩

theorem Shape.formula (h : Shape N s m b) :
    2*turns s m b+1 - 2*(turns s m b/s)=N-2*(m-1) := by
  have r := h.bounds
  have a := Nat.le_mul_of_pos_right s h.mult
  have k := h.eqn
  have e : turns s m b/s = if b then m else m-1 := by
    cases b
    · simp only [turns,Bool.false_eq_true,↓reduceIte]
      apply (Nat.div_eq_of_lt_le ?_ ?_)
      · rw [Nat.mul_comm (m-1) s,Nat.mul_sub,Nat.mul_one]; omega
      · rw [show m-1+1=m by omega,Nat.mul_comm m s]; omega
    · simp only [turns,ite_true]
      apply (Nat.div_eq_of_lt_le ?_ ?_)
      · rw [Nat.mul_comm m s]; omega
      · rw [Nat.mul_comm (m+1) s,Nat.mul_add,Nat.mul_one]; omega
  rw [e,turns]
  split <;> split at k <;> first | contradiction | omega

/-- With the external short representative and a path to a minimum,
the numerical floor bound gives the advertised excess, for either sign. -/
theorem Shape.larger (h : Shape N s m b) (hs : 3≤s) (hm : 2≤m)
    {n : Nat} (upper : n≤2*turns s m b+1-2*(turns s m b/s)) (attains : Attains (stride N s) n) :
    ∃ e, 4≤e ∧ 0<e ∧ HasExcess n (stride N s) e := by
  rw [h.formula] at upper
  have k := h.bounds
  apply hard_if_attains (e:=4) attains (by rw [stride_length]; omega) _ (by decide)
  intro B y l p
  rw [stride_length] at l ⊢
  have c := h.eqn
  exact torus_stride_peak (m:=m) hs hm (by rw [Nat.mul_assoc]; split at c <;> omega) l p

theorem doubling_hard (I : Interpretation K)
    (reach : ∀ p, IsPetalWord p → Attains p (I.minimum (I.kind p))) :
    I.minimum (I.kind (linearWord 2))=(linearWord 2).length ∧
    ∀ n, 3≤n → ∃ e, 0<e ∧ HasExcess (I.minimum (I.kind (linearWord n))) (linearWord n) e := by
  refine ⟨(knot_reading I 1 le_rfl).2.2.1,?_⟩
  intro n hn
  have lt : I.minimum (I.kind (linearWord n)) < (linearWord n).length := by
    have l := (knot_reading I (n/2) (by omega)).2.2
    rw [linearWord_length]
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with eq|eq
    · have : linearWord n=linearWord (2*(n/2)) := congrArg _ eq
      rw [this,l.1]; omega
    · have : linearWord n=linearWord (2*(n/2)+1) := congrArg _ eq
      rw [this,l.2]; omega
  obtain ⟨e,_,p,h⟩ := hard_if_attains (e:=2) (reach _ (linearWord_isPetalWord n)) lt
    (fun _ _ k c => (theorem11 (linearWord_isPetalWord _) (theorem12_rigid _ (by omega)) k c).1)
    (by decide)
  exact ⟨e,p,h⟩

/-- Interface to braid closure on a fixed number of strands. The
conjugacy and grid rules apply independently of a stride. -/
structure Readout (s : Nat) (K G : Type*) [Group G] where
  gen : Nat → G
  rel : Artin s gen
  kind : Word → K
  close : G → K
  grid : ∀ p, IsPetalWord p → 3≤p.length → (wraps p).length=s →
    kind p=close (eval gen (read p))
  cyclic : ∀ x y, close (x*y)=close (y*x)

theorem Shape.geometric (h : Shape N s m b) (c : Readout s K G) :
    c.kind (stride N s)=c.close (eval c.gen (standard s (turns s m b) b)) := by
  have a := h.bounds
  obtain ⟨n,z,e⟩ := h.braid c.rel
  rw [c.grid _ h.word (by rw [stride_length]; omega) n]
  let x := eval c.gen (read (stride N s))
  let y := eval c.gen (standard s (turns s m b) b)
  calc
    c.close x = c.close (z⁻¹*(z*x)) := by rw [inv_mul_cancel_left]
    _ = c.close ((z*x)*z⁻¹) := c.cyclic _ _
    _ = c.close y := by change z*x=y*z at e; rw [e,mul_inv_cancel_right]

theorem Shape.hard (h : Shape N s m b) (hs : 3≤s) (hm : 2≤m)
    (c : Readout s K G) (μ : K → Nat)
    (reach : ∀ p, IsPetalWord p → Attains p (μ (c.kind p)))
    (kim : ∀ t, s<t → s.Coprime t → ∀ sign,
      μ (c.close (eval c.gen (standard s t sign))) ≤ 2*t+1-2*(t/s)) :
    ∃ e, 4≤e ∧ 0<e ∧ HasExcess (μ (c.kind (stride N s))) (stride N s) e := by
  apply h.larger hs hm _ (reach _ h.word)
  rw [h.geometric c]
  have a := Nat.mul_le_mul_left s hm
  apply kim
  · unfold turns; split <;> omega
  · have dx := Nat.gcd_dvd_left s (turns s m b)
    have dy := Nat.gcd_dvd_right s (turns s m b)
    have t := Nat.dvd_trans dx (Nat.dvd_mul_right s m)
    apply Nat.dvd_one.mp
    generalize s.gcd (turns s m b) = u at t dy ⊢
    unfold turns at dy
    split at dy
    · have z := Nat.dvd_sub dy t
      rwa [show s*m+1-s*m=1 by omega] at z
    · have z := Nat.dvd_sub t dy
      rwa [show s*m-(s*m-1)=1 by omega] at z

end HardPetal.Grid
#print axioms HardPetal.Grid.Shape.geometric
#print axioms HardPetal.Grid.Shape.hard
#print axioms HardPetal.Grid.Shape.braid
#print axioms HardPetal.Grid.Shape.larger
#print axioms HardPetal.Grid.doubling_hard
