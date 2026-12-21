import FlatSky

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

open Metric

def away (x z : ℝ) := {p : V | p.1≠x ∨ p.2.2≠z}
theorem linear_x : IsLinearMap ℝ (fun p : V => p.1) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
theorem linear_z : IsLinearMap ℝ (fun p : V => p.2.2) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
theorem linear_y : IsLinearMap ℝ (fun p : V => p.2.1) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem corner {x y z r u v : ℝ} (a : |u|<r) (b : |v|<r) :
    (x+u,y,z+v) ∈ ball (x,y,z) r := by
  simp [mem_ball,Prod.dist_eq,max_lt_iff,a,b]

theorem puncture (x y z : ℝ) {r : ℝ} (h : 0<r) :
    IsConnected (ball (x,y,z) r ∩ away x z) := by
  let B := ball (x,y,z) r
  let l := B ∩ {p : V | p.1<x}
  let a := B ∩ {p : V | z<p.2.2}
  let b := B ∩ {p : V | x<p.1}
  let d := B ∩ {p : V | p.2.2<z}
  have u : |r/2|<r := by rw [abs_of_pos (by positivity)];linarith
  have v : |-(r/2)|<r := by rwa [abs_neg]
  have e : ball (x,y,z) r ∩ away x z=l ∪ a ∪ b ∪ d := by
    ext;simp only [l,a,b,d,B,away,mem_inter_iff,mem_union,mem_ofPred_eq]
    grind
  rw [e]
  have p : (x+ -(r/2),y,z+r/2)∈l := ⟨corner v u,by dsimp;linarith⟩
  have k : (x+r/2,y,z+r/2)∈b := ⟨corner u u,by dsimp;linarith⟩
  have w : (x+r/2,y,z+ -(r/2))∈d := ⟨corner u v,by dsimp;linarith⟩
  have t : Convex ℝ B := convex_ball ..
  have j : IsPreconnected (l∪a) := IsPreconnected.union _ p ⟨p.1,by dsimp;linarith⟩
    (t.inter (convex_halfSpace_lt linear_x x)).isPreconnected
    (t.inter (convex_halfSpace_gt linear_z z)).isPreconnected
  have g : IsPreconnected (l∪a∪b) := j.union _ (.inr ⟨k.1,by dsimp;linarith⟩) k
    (t.inter (convex_halfSpace_gt linear_x x)).isPreconnected
  exact ⟨⟨_,.inr w⟩,g.union _ (.inr ⟨w.1,by dsimp;linarith⟩) w
    (t.inter (convex_halfSpace_lt linear_z z)).isPreconnected⟩

theorem away_dense (x z : ℝ) : Dense (away x z) := by
  rintro ⟨a,b,c⟩
  by_cases l : (a,b,c)∈away x z
  · exact subset_closure l
  simp [away] at l
  obtain ⟨rfl,rfl⟩ := l
  rw [Metric.mem_closure_iff]
  intro r h
  obtain ⟨p,k,b⟩ := (puncture a b c h).1
  exact ⟨p,b,by rw [dist_comm];exact k⟩

theorem thick_axis {S A : Set V} (o : IsOpen A) (u : IsOpen S) (x z : ℝ)
    (g : A ∩ away x z ⊆ S) : Thick A S := by
  rintro ⟨a,b,c⟩ p U v m
  by_cases k : (a,b,c)∈S
  · obtain ⟨r,h,e⟩ := isOpen_iff.mp (u.inter v) _ ⟨k,m⟩
    refine ⟨_,isOpen_ball,mem_ball_self h,e.trans inter_subset_right,?_⟩
    rw [inter_eq_self_of_subset_left (e.trans inter_subset_left)]
    exact ⟨⟨_,mem_ball_self h⟩,(convex_ball ..).isPreconnected⟩
  have t : (a,b,c)∉away x z := fun w => k (g ⟨p,w⟩)
  simp [away] at t
  obtain ⟨rfl,rfl⟩ := t
  obtain ⟨r,h,e⟩ := isOpen_iff.mp (o.inter v) _ ⟨p,m⟩
  exact ⟨_,isOpen_ball,mem_ball_self h,e.trans inter_subset_right,
    (puncture a b c h).subset_closure (fun _ w => ⟨w.1,g ⟨(e w.1).1,w.2⟩⟩)
      (fun _ w => isOpen_ball.inter_closure ⟨w.1,away_dense a c _⟩)⟩

end
end HardPetal.Flat
