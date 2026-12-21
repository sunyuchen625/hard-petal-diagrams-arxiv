import PetalWalk

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

def read (n : ℕ) (y : Labels) :=
  (List.range (2*n+1)).map fun i => ⌊(visit n y i enter).2.1⌋₊

theorem read_eq {p : Word} (l : p.length=2*n+1) :
    read n (Board.heights p)=p := by
  unfold read
  apply List.ext_getElem
  · simp [l]
  intro i a b
  rw [List.getElem_map,List.getElem_range,(endpoints ..).1,apex,height_at b]
  simp

theorem next_visit (h : 1≤n) (s : Row (2*n+1) y) (l : i<2*n+1) :
    visit n y i leave=visit n y ((i+1)%(2*n+1)) enter ∧
    (inArm n y i ∪ outArm n y ((i+1)%(2*n+1)) =
      arc (rod n (slope n (i+1)) (y (i+1)) ((fan n).b i))
        (rod n (slope n (i+1)) (y (i+1)) ((fan n).a (i+1)))) := by
  constructor
  · rw [(endpoints ..).2,(endpoints ..).1,←indices l s]
  have k : outArm n y ((i+1)%(2*n+1))=outArm n y (i+1) := by
    rcases (show i+1≤2*n+1 from l).eq_or_lt with e|e
    · rw [e,Nat.mod_self,closed h s]
    rw [Nat.mod_eq_of_lt e]
  rw [k,←split h l]
  rfl

theorem visit_center (h : 1≤n) (l : i<2*n+1) (u : Period) :
    proj n (visit n y i u)=0 ↔ u=enter ∨ u=leave := by
  constructor
  · intro e
    rw [times] at e
    have r : peak u=0 := by
      have a := (peak_bounds u.2.1 u.2.2).1
      exact le_antisymm (le_of_not_gt (fun b => ray_ne h l b _ e)) a
    have a := u.2.1
    have b := u.2.2
    unfold peak at r
    have z : (u:ℝ)=0 ∨ (u:ℝ)=3 := by
      by_contra! m
      have v : 0<min (min (u:ℝ) (3-u)) 1 :=
        lt_min (lt_min (by grind) (by grind)) zero_lt_one
      exact v.ne' r
    exact z.imp (fun a => Subtype.ext a) (fun a => Subtype.ext a)
  rintro (rfl|rfl) <;> simp only [(endpoints ..).1,(endpoints ..).2,projected]

end
end HardPetal.Petal
