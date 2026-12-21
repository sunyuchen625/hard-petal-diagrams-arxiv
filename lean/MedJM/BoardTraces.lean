import BoardBend

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {r s t x a b : ℝ}
theorem peak_left (_h : 0≤r) (k : r≤1) : peak r=r := by
  unfold peak;rw [min_eq_left (show r≤3-r by linarith),min_eq_left k]

theorem peak_mid (h : 0≤r) (k : r≤1) : peak (1+r)=1 := by
  unfold peak;rw [min_eq_right (le_min (by linarith) (by linarith))]

theorem peak_right (_h : 0≤r) (k : r≤1) : peak (3-r)=r := by
  unfold peak;rw [min_eq_right (show 3-(3-r)≤3-r by linarith),min_eq_left (by linarith)];ring

theorem peak_bounds (h : 0≤r) (k : r≤3) : 0≤peak r ∧ peak r≤1 := by
  unfold peak;exact ⟨le_min (le_min h (by linarith)) zero_le_one,min_le_right ..⟩

theorem entry0 (a b r : ℝ) : blend r a (atStep a b 1)=atStep a b r := by
  unfold atStep blend;ring
theorem entry1 (a b r : ℝ) : blend r (atStep a b 1) (atStep a b 2)=atStep a b (1+r) := by
  unfold atStep blend;ring
theorem entry2 (a b r : ℝ) : blend r b (atStep a b 2)=atStep a b (3-r) := by
  unfold atStep blend;ring

theorem arc3_Z {P : Rule} {z w f g : ℝ}
    (h : ∀ t : ℝ, 0≤t → t≤3 → P x (atStep a b t) (blend (peak t) z w) (blend (peak t) f g)) :
    Wires .Z P (arc3 x a b z w) (arc3 x a b f g) := by
  refine .join (.join (.Z ?_) (.Z ?_)) (.Z ?_)
  · intro r l u
    rw [stay,entry0]
    simpa only [peak_left l u] using h r l (by linarith)
  · intro r l u
    rw [stay,entry1,stay,stay]
    simpa [peak_mid l u,blend] using h (1+r) (by linarith) (by linarith)
  · intro r l u
    rw [stay,entry2]
    simpa only [peak_right l u] using h (3-r) (by linarith) (by linarith)

theorem arc3_at {y z w f : ℝ} (m : (x,y,z)∈arc3 f a b r w) :
    x=f ∧ ∃ t : ℝ, 0≤t ∧ t≤3 ∧ y=atStep a b t ∧ z=blend (peak t) r w := by
  rcases m with ((m|m)|m) <;> obtain ⟨t,k,l,g⟩ := interp.mp m <;>
    simp only [stay,entry0,entry1,entry2,Prod.mk.injEq] at g <;> obtain ⟨rfl,rfl,rfl⟩ := g
  · exact ⟨rfl,t,k,by linarith,rfl,by rw [peak_left k l]⟩
  · exact ⟨rfl,1+t,by linarith,by linarith,rfl,by simp [peak_mid k l,blend]⟩
  exact ⟨rfl,3-t,by linarith,by linarith,rfl,by rw [peak_right k l]⟩

end
end HardPetal.Board
