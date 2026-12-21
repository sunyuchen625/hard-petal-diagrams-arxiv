import TorusPoints

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- Parametric descriptions of a crossing tile. Both strands run
in increasing y. Their projected x coordinates meet at the center. -/
def top (b : Bool) (t y : ℝ) : V :=
  (Vertical.blend (clip 1 (y-t+1/2)) (fromLane b) (fromLane (!b)),y,Loom.depth t y)

def bottom (b : Bool) (t y : ℝ) : V :=
  (Vertical.blend ((y-t+1)/2) (fromLane (!b)) (fromLane b),y,1)

variable {t y : ℝ} {q i : ℕ} {b : Bool}

theorem top_start (h : t-1≤y) (u : y≤t-1/2) :
    top b t y=(fromLane b,y,2*(t-y)-1) := by
  rw [top,left (by linarith),Loom.ramp_down h u]
  simp [Vertical.blend]

theorem top_stop (h : t+1/2≤y) (u : y≤t+1) :
    top b t y=(fromLane (!b),y,2*(y-t)-1) := by
  rw [top,right zero_le_one (by linarith),Loom.ramp_up h u]
  simp [Vertical.blend]

theorem top_mid (h : t-1/2≤y) (u : y≤t+1/2) :
    top b t y=(Vertical.blend (y-t+1/2) (fromLane b) (fromLane (!b)),y,0) := by
  rw [top,center (by linarith) (by linarith),Loom.trough h u]

theorem pass (a : -3≤y) (p : y≤tick q-1) (lo : t-1≤y) (hi : y≤t+1) (b : Bool) :
    two q (y,1) (oriented b (2*(y-t+1)))={top b t y,bottom b t y} := by
  cases b
  · change two q (y,1) (-(2*(y-t+1)))=_
    rw [two]
    have back : single q (y,1) (-(2*(y-t+1)))=single q (y,1) (-(2*(y-t+1))+8) :=
      by simp only [single,cycle8]
    rw [back,active a p (by linarith) (by linarith),active a p (by linarith) (by linarith),
        fourth (by linarith) (by linarith),pair_comm]
    congr 1
    · rcases le_total y (t-1/2) with h|h
      · rw [third (by linarith) (by linarith),top_start lo h]
        norm_num [fromLane]; ring
      rcases le_total y (t+1/2) with k|k
      · rw [second (by linarith) (by linarith),top_mid h k]
        norm_num [fromLane,Vertical.blend]; ring
      · rw [first (by linarith) (by linarith),top_stop k hi]
        norm_num [fromLane]; ring
    · norm_num [bottom,Vertical.blend,fromLane]; ring
  · change two q (y,1) (2*(y-t+1))=_
    rw [two,active a p (by linarith) (by linarith),active a p (by linarith) (by linarith)]
    have d := fourth (t:=2*(y-t+1)+4) (by linarith) (by linarith)
    rw [d]
    congr 1
    · rcases le_total y (t-1/2) with h|h
      · rw [first (by linarith) (by linarith),top_start lo h]
        norm_num [fromLane]; ring
      rcases le_total y (t+1/2) with k|k
      · rw [second (by linarith) (by linarith),top_mid h k]
        norm_num [fromLane,Vertical.blend]; ring
      · rw [third (by linarith) (by linarith),top_stop k hi]
        norm_num [fromLane]; ring
    · norm_num [bottom,Vertical.blend,fromLane]

theorem on_tile (a : i<q) (h : Loom.slot i y) (b : Bool) :
    two q (y,1) (oriented b (phase q y))=
      {top b (tick i) y,bottom b (tick i) y} := by
  rw [across a h,skip_period]
  exact pass (by linarith [tick_nn i,h.1]) (by linarith [tick_lt a,h.2]) h.1 h.2 b

theorem crossing (b : Bool) (a : t-1≤y) (c : y≤t+1) :
    ((top b t y).1=(bottom b t y).1 ↔ y=t) ∧
    (top b t t=(1,t,0) ∧ bottom b t t=(1,t,1)) ∧
    (y<t → ((bottom b t y).1<(top b t y).1 ↔ b=true)) ∧
    (t<y → ((top b t y).1<(bottom b t y).1 ↔ b=true)) := by
  rw [top_mid (show t-1/2≤t by linarith) (by linarith)]
  rcases le_total y (t-1/2) with e|e
  · rw [top_start a e]
    cases b <;> simp [bottom,fromLane,Vertical.blend] <;> grind
  rcases le_total y (t+1/2) with f|f
  · rw [top_mid e f]
    cases b <;> simp [bottom,fromLane,Vertical.blend] <;> grind
  · rw [top_stop f c]
    cases b <;> simp [bottom,fromLane,Vertical.blend] <;> grind

end
end HardPetal.Torus
