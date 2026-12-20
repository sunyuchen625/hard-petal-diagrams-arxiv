import WarpFlat

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

theorem flatten_one {i : ℕ} (h : i<N) :
    Wires .Z g.flatten (bar (g.here i) (g.other (i+1)) (tick i) 1) (g.stage i) := by
  rw [stage]
  split
  · next e =>
    rw [←e,zone,bar]
    rw [divide (g.here i) 1 (b:=tick i+1/2) (by linarith) (by linarith),
      divide (g.here i) 1 (b:=tick i-1/2) (by linarith) (by linarith)]
    repeat' apply Wires.join
    all_goals
      apply Wires.Z
      intro r l u
      simp only [stay]
      apply g.flatten_move h e
      · unfold slot blend; constructor <;> linarith
    · rw [ramp_down (by unfold blend;linarith) (by unfold blend;linarith)]
      unfold blend;ring
    · rw [trough (by unfold blend;linarith) (by unfold blend;linarith)]
    · rw [ramp_up (by unfold blend;linarith) (by unfold blend;linarith)]
      unfold blend;ring
  · next e =>
    have p : Poly (bar (g.here i) (g.other (i+1)) (tick i) 1) :=
      .join (.join (.line ..) (.line ..)) (.line ..)
    apply p.fixed
    intro x y z k
    exact g.hold h (bar_inside k) (fun s => (e s).elim) z

theorem trim : Iso g.sorted g.trimmed := by
  apply Wires.iso _ g.flatten_safe (d:=.Z)
  unfold sorted trimmed normalized waiting parallels closing
  refine ((Wires.finite (Set.finite_Iio _) (fun _ h => g.flatten_one h)).join
    ((Wires.finite (Set.finite_Iic _) (fun _ h =>
      (g.flatten_gap h 0).join (g.flatten_gap h 2))).join
    (Wires.finite (Set.finite_Iio _) (fun _ h => g.flatten_under h)))).join
    ((g.flatten_end 0).join (g.flatten_end 2))

theorem tighten : Iso g.raw g.trimmed :=
  ((g.wrap.trans g.slant).trans g.sort).trans g.trim

end Loom

end
end HardPetal.Warp
