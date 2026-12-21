import BoardFrame

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {n : ℕ} {x y h : Labels} {a b c f r s : ℝ}

def Scale (n : ℕ) (x h : Labels) (u _ z w : ℝ) :=
  z=0 ∧ w=0 ∨ ∃ i<n, u=x i ∧ 0<z ∧ w=z*h i

theorem scale_safe (p : Row n x) (k : ∀ i<n, 0<h i) : Safe (Scale n x h) := by
  rintro _ _ _ _ _ _ (⟨rfl,rfl⟩|⟨i,l,rfl,a,rfl⟩) (⟨rfl,rfl⟩|⟨j,m,t,b,rfl⟩)
  · exact ⟨id,id⟩
  · exact ⟨fun _ => (mul_pos b (k _ m)).le,fun _ => mul_pos b (k _ m)⟩
  · exact ⟨fun z => (not_le.mpr a z).elim,fun z => (not_le.mpr a z.le).elim⟩
  · obtain rfl := p.uniq l m t
    exact ⟨fun u => mul_le_mul_of_nonneg_right u (k _ l).le,
      fun u => mul_lt_mul_of_pos_right u (k _ l)⟩

theorem scale_top {i : ℕ} (t : i<n) (a b : ℝ) :
    Wires .Z (Scale n x h) (top (x i) a b 1) (top (x i) a b (h i)) := by
  have pinw (u : ℝ) : Wires .Z (Scale n x h) (pin (x i) u 1) (pin (x i) u (h i)) := by
    apply Wires.Z
    intro r l _
    rw [stay,stay,show blend r 0 1=r by simp [blend]]
    rcases l.eq_or_lt with rfl|l
    · exact .inl ⟨rfl,by simp [blend]⟩
    exact .inr ⟨i,t,rfl,l,by simp [blend]⟩
  refine .join (.join (pinw _) (.Z ?_)) (pinw _)
  intro r _ _
  rw [stay,stay,stay]
  exact .inr ⟨i,t,rfl,one_pos,by simp⟩

theorem deepen (p : Row n x) (k : ∀ i<n, 0<h i) (y : Labels) :
    Iso (board n x y) (tier n x y h) := by
  refine Wires.iso (d:=.Z) ?_ (scale_safe p k)
  refine Wires.finite (Set.finite_Iio _) (fun i t => Wires.join (scale_top t _ _) (.Z ?_))
  intros
  simp only [stay]
  exact .inl ⟨rfl,rfl⟩

def depth (a b : ℝ) := 1+(max a b-min a b)

theorem depth_pos (a b : ℝ) : 0<depth a b := by
  unfold depth;linarith [show min a b ≤ max a b from min_le_max]

def outside (a b c f : ℝ) :=
  max a b < min c f ∨ (min a b < min c f ∧ max c f < max a b)

def separate (a b c f : ℝ) := outside a b c f ∨ outside c f a b

theorem outside_crown (e : outside a b c f)
    (l : crown a b (depth a b) r s) (m : crown c f (depth c f) r s) : False := by
  rcases e with k|⟨u,v⟩
  · exact (not_le.mpr k (m.2.2.1.1.trans l.2.2.1.2))
  have y := u.trans_le m.2.2.1.1
  have z := m.2.2.1.2.trans_lt v
  have g := m.2.1
  rcases l.2.2.2 with t|t|t
  · rw [t] at y z; rcases le_total a b with e|e
    · rw [min_eq_left e] at y;exact lt_irrefl _ y
    · rw [max_eq_left e] at z;exact lt_irrefl _ z
  · rw [t] at y z; rcases le_total a b with e|e
    · rw [max_eq_right e] at z;exact lt_irrefl _ z
    · rw [min_eq_right e] at y;exact lt_irrefl _ y
  · unfold depth at t g;linarith

theorem separate.no (e : separate a b c f)
    (l : crown a b (depth a b) r s) (m : crown c f (depth c f) r s) : False :=
  e.elim (fun k => outside_crown k l m) fun k => outside_crown k m l

end
end HardPetal.Board
