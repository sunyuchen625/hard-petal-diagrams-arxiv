import AngularCones

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

theorem covered (n : ℕ) (x : Plane) : ∃ i<L n, x∈wedge n i := by
  by_contra! ne
  have step (i : ℕ) (l : i<L n) (p : 0≤det (dir n i) x) : 0<det (dir n (next n i)) x := by
    by_contra! g
    exact ne i l ⟨p,by rw [Zone.reverse];exact neg_nonneg.mpr g⟩
  have run (i j : ℕ) (e : i≤j) (l : j<L n) (p : 0≤det (dir n i) x) :
      0≤det (dir n j) x := by
    induction j, e using Nat.le_induction with
    | base => exact p
    | succ b r ih =>
      have g := step b (by omega) (ih (by omega))
      rw [next,ite_eq_right l.ne] at g;exact g.le
  have opp : det (dir n (N n)) x= -det (dir n 0) x := by
    have a := antipode (n:=n) (i:=0) (by unfold N;omega)
    rw [zero_add] at a
    rw [a];simp [det];ring
  unfold N L at *
  rcases le_or_gt 0 (det (dir n 0) x) with e|e
  · have v := step (2*n) (by omega) (run 0 _ (by omega) (by omega) e)
    rw [next,ite_eq_right (by unfold L;omega),opp] at v
    linarith
  have v := step (4*n+1) (by omega) (run (2*n+1) _ (by omega) (by omega) (by linarith))
  rw [next,ite_eq_left (by unfold L;omega)] at v
  linarith

theorem pieces (h : 1≤n) (l : i<L n) (k : x≠0) (b : x∈wedge n i) :
    x∈gap n i ∨ x∈beam n i ∨ x∈beam n (next n i) := by
  obtain ⟨a,c⟩ := b
  have p := direct h l
  have r := recover p x
  rcases a.eq_or_lt with e|e
  · rw [←e,zero_div,zero_smul,add_zero] at r
    rcases c.eq_or_lt with f|f
    · rw [←f,zero_div,zero_smul] at r;exact (k r).elim
    exact .inr (.inl ⟨_,div_pos f p,r⟩)
  rcases c.eq_or_lt with f|f
  · rw [←f,zero_div,zero_smul,zero_add] at r
    exact .inr (.inr ⟨_,div_pos e p,r⟩)
  exact .inl ⟨e,f⟩

theorem sides (h : 1≤n) (l : i<L n) (p : x∈beam n i) :
    x∈wedge n i ∧ x∈wedge n (prev n i) := by
  obtain ⟨t,a,rfl⟩ := p
  have r := direct h (precedes l)
  rw [forward l] at r
  simp only [wedge,mem_ofPred_eq,forward l,det_right,det_left,Zone.self,mul_zero,le_refl,
    mul_nonneg_iff_of_pos_left a,(direct h l).le,r.le,and_self]

end
end HardPetal.Angular
