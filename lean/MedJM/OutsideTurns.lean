import OutsideSector

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

theorem same_sign (p : 0<a*b) : 0<a ↔ 0<b := by
  rcases mul_pos_iff.mp p with h|h
  · exact iff_of_true h.1 h.2
  exact iff_of_false h.1.not_gt h.2.not_gt

theorem skip (_k : 1≤n) (h : i<2*n) : i ≠ (i+1+1)%(2*n+1) := by
  rcases (show i+1+1≤2*n+1 by omega).eq_or_lt with d|d
  · rw [d,Nat.mod_self]
    omega
  rw [Nat.mod_eq_of_lt d]
  omega

namespace Drawing
variable (p : Drawing n K)

theorem incoming_sign (a : i<2*n+1) (P : Plane) :
    0<det (p.R i) P ↔ 0<det P (p.L ((i+1)%(2*n+1))) := by
  obtain ⟨c,h,g⟩ := p.straight _ a
  change p.R i=(-c) • p.L _ at g
  rw [g,show det ((-c) • p.L ((i+1)%(2*n+1))) P=
      c*det P (p.L ((i+1)%(2*n+1))) by simp [det];ring]
  exact (mul_pos_iff_of_pos_left h)

theorem turn_sign (a : i<2*n+1) :
    0<det (p.L i) (p.R i) ↔ 0<det (p.L ((i+1)%(2*n+1))) (p.L i) := by
  obtain ⟨c,h,g⟩ := p.straight _ a
  change p.R i=(-c) • p.L _ at g
  rw [g,show det (p.L i) ((-c) • p.L ((i+1)%(2*n+1)))=
      c*det (p.L ((i+1)%(2*n+1))) (p.L i) by simp [det];ring]
  exact mul_pos_iff_of_pos_left h

theorem following (a : i<2*n) :
    0<det (p.L i) (p.R i) ↔ 0<det (p.L (i+1)) (p.R (i+1)) := by
  have u : i<2*n+1 := by omega
  have v : i+1<2*n+1 := by omega
  have k := advance v
  have s := skip p.count a
  have e := different p.count v
  have t := p.sector v u (by omega) s
  have w := p.sector u k s.symm (by rw [Nat.mod_eq_of_lt v]; exact e.symm)
  rw [p.turn_sign u,p.turn_sign v,Nat.mod_eq_of_lt v]
  have q := p.incoming_sign u (p.L ((i+1+1)%(2*n+1)))
  rw [Nat.mod_eq_of_lt v] at q
  exact (same_sign t).trans ((p.incoming_sign v _).trans ((same_sign w).trans q))

theorem orientation (a : i<2*n+1) :
    0<det (p.L i) (p.R i) ↔ 0<det (p.L 0) (p.R 0) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i h => exact (p.following (by omega : i<2*n)).symm.trans (h (by omega))

def forward (d : 0<det (p.L 0) (p.R 0)) : Raw n K where
  count := p.count
  center := p.center
  height := p.height
  distinct := p.distinct
  left := p.left
  right := p.right
  local_order := ⟨p.straight,fun _ a => (p.orientation a).mpr d,fun _ a _ b => p.sector a b⟩
  outer := p.outer
  simple := p.simple
  apart := p.apart
  touch := p.touch
  trace := p.trace

end Drawing

end
end HardPetal.Petal.Fill.Outside
