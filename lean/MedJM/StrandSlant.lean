import StrandSlide

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

theorem left_tip {i : ℕ} (h : i<N) :
    g.Along (g.c i) (tick i) (tick i-1) := by
  have := g.count
  refine ⟨i,by omega,rfl,1,zero_le_one,le_rfl,?_⟩
  simp [high,Loom.high,h,blend]

theorem right_tip {i : ℕ} (h : i<N) :
    g.Along (g.c (i+D)) (tick i) (tick i+1) := by
  refine ⟨i+D,by omega,rfl,0,le_rfl,zero_le_one,?_⟩
  simp [low,blend]

theorem slant_left {i : ℕ} (h : i<N) {r : ℝ} (l : 0≤r) (u : r≤1) :
    g.Slant (g.c i) (blend r 1 0) (tick i) (blend r (tick i-1) (tick i-1/2)) := by
  refine ⟨fun t => ⟨i,h,rfl,?_,?_⟩,?_,?_⟩
  · rw [abs_le]; unfold blend; constructor <;> linarith
  · rcases u.eq_or_lt with rfl|e
    · left; exact ⟨by norm_num [blend],0,by simp [blend]⟩
    · right; exact ⟨by unfold blend;linarith,.inl ⟨rfl,by unfold blend;ring⟩⟩
  · intro e
    have k : r=0 := by unfold blend at e; linarith
    simpa [k,blend] using g.left_tip h
  · unfold blend; intro; linarith

theorem slant_right {i : ℕ} (h : i<N) {r : ℝ} (l : 0≤r) (u : r≤1) :
    g.Slant (g.c (i+D)) (blend r 0 1) (tick i) (blend r (tick i+1/2) (tick i+1)) := by
  refine ⟨fun t => ⟨i,h,rfl,?_,?_⟩,?_,?_⟩
  · rw [abs_le]; unfold blend; constructor <;> linarith
  · rcases l.eq_or_lt with rfl|e
    · left; exact ⟨by norm_num [blend],1,by simp [blend]; ring⟩
    · right; exact ⟨by unfold blend;linarith,.inr ⟨rfl,by unfold blend;ring⟩⟩
  · intro e
    have k : r=1 := by unfold blend at e; linarith
    simpa [k,blend] using g.right_tip h
  · unfold blend; intro; linarith

theorem slant_bar {i : ℕ} (h : i<N) :
    Wires .Y g.Slant (bar (g.c i) (g.c (i+D)) (tick i) 0)
      (bar (g.c i) (g.c (i+D)) (tick i) 1) := by
  simp only [bar,zero_div,sub_zero,add_zero]
  apply Wires.join
  · apply Wires.join
    · apply Wires.Y
      intro r a b
      rw [stay,stay]
      exact g.slant_left h a b
    · apply Wires.Y
      intro r a b
      rw [stay,stay]
      refine ⟨fun _ => ⟨i,h,rfl,?_,.inl ⟨rfl,r,rfl,?_⟩⟩,by simp,by simp⟩
      · rw [abs_le]; unfold blend; constructor <;> linarith
      · unfold blend; ring
  · apply Wires.Y
    intro r a b
    rw [stay,stay]
    exact g.slant_right h a b

theorem slant_link {j : ℕ} (h : j<N+D) : Wires .Y g.Slant (g.link 0 j) (g.link 1 j) := by
  apply Wires.Y
  intro r a b
  rw [stay,stay]
  exact ⟨by simp,fun _ => ⟨j,h,rfl,r,a,b,rfl,rfl⟩,by simp⟩


theorem slant_end {j : ℕ} (h : j<D) :
    Wires .Y g.Slant (Gate.bridge (g.c j) (-4) (tick N))
      (Gate.bridge (g.c j) (-4) (tick N)) := by
  have a : g.Along (g.c j) (-4) (-4) :=
    ⟨j,by omega,rfl,0,le_rfl,zero_le_one,by simp [blend,low,h]⟩
  have b : g.Along (g.c j) (tick N) (tick N) :=
    ⟨N+j,by omega,(g.back h).symm,1,zero_le_one,le_rfl,
      by simp [blend,high,Loom.high,show ¬N+j<N by omega]⟩
  unfold Gate.bridge
  repeat' apply Wires.join
  all_goals apply Wires.Y; intro r l u; simp only [stay]
  · exact ⟨fun e => by unfold blend at e;linarith,fun _ => a,fun _ => rfl⟩
  · exact ⟨by norm_num,by norm_num,fun _ => rfl⟩
  · exact ⟨fun e => by unfold blend at e;linarith,fun _ => b,fun _ => rfl⟩

theorem slant : Iso (g.threaded 0) (g.threaded 1) := by
  apply Wires.iso _ g.slant_safe (d:=.Y)
  apply Wires.join
  · apply Wires.join
    · exact Wires.finite (Set.finite_Iio _) fun _ h => g.slant_bar h
    · exact Wires.finite (Set.finite_Iio _) fun _ h => g.slant_link h
  · exact Wires.finite (Set.finite_Iio _) fun _ h => g.slant_end h


end Web

end
end HardPetal.Strand
