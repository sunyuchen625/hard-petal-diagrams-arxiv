import RealScene
import Boundary
namespace ReturnGrid
noncomputable section
open Set
theorem scalarParam {a b : ℤ} {x : ℝ} (h : coordBetween a b x) :
    ∃t∈Icc (0:ℝ) 1,(1-t)*(a:ℝ)+t*(b:ℝ)=x := by
  have h' : x∈segment ℝ (a:ℝ) (b:ℝ) := by
    rw [segment_eq_uIcc,mem_uIcc]; exact h
  rw [segment_eq_image] at h'; exact h'
theorem axisBox {e : Edge} (ha : axisAligned e) (p : Space) : p∈line e ↔ p∈rectangle e := by
  refine ⟨inBox_of_segment e,?_⟩
  rcases e with ⟨⟨a,b,c⟩,⟨A,B,C⟩⟩; rcases p with ⟨x,y,z⟩
  rintro ⟨hx,hy,hz⟩
  have same {a : ℤ} {x : ℝ} (h : coordBetween a a x) : x=(a:ℝ) := by rcases h with h|h <;> exact le_antisymm h.2 h.1
  change (a=A ∧ b=B) ∨ (a=A ∧ c=C) ∨ (b=B ∧ c=C) at ha
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain rfl := same hx; obtain rfl := same hy; obtain ⟨t,ht,H⟩ := scalarParam hz
    rw [line,segment_eq_image]; refine ⟨t,ht,?_⟩
    apply Prod.ext <;> first | apply Prod.ext | skip
    all_goals dsimp [point,Prod.smul_mk,Prod.mk_add_mk] at *; first | exact H | ring
  · obtain rfl := same hx; obtain rfl := same hz; obtain ⟨t,ht,H⟩ := scalarParam hy
    rw [line,segment_eq_image]; refine ⟨t,ht,?_⟩
    apply Prod.ext <;> first | apply Prod.ext | skip
    all_goals dsimp [point,Prod.smul_mk,Prod.mk_add_mk] at *; first | exact H | ring
  · obtain rfl := same hy; obtain rfl := same hz; obtain ⟨t,ht,H⟩ := scalarParam hx
    rw [line,segment_eq_image]; refine ⟨t,ht,?_⟩
    apply Prod.ext <;> first | apply Prod.ext | skip
    all_goals dsimp [point,Prod.smul_mk,Prod.mk_add_mk] at *; first | exact H | ring
def strand (s : Move) (l : Layout) (o : Bool) : Set Space := {p | ∃e∈pathEdges s l o,p∈line e}
theorem strandWall {k : Int} (hk : 1≤k) (s : Move) (o : Bool) (p : Space) :
    let l := layout k s.branch
    p∈strand s l o ↔ wall s l o (encode p) := by
  dsimp only
  have h := pathBoxWall hk s o (encode p)
  dsimp only at h; rw [←h]
  constructor
  · rintro ⟨e,he,h⟩; exact ⟨e,he,(box_iff ..).mpr (inBox_of_segment _ h)⟩
  · rintro ⟨e,he,h⟩; exact ⟨e,he,(axisBox (pathAligned _ _ _ _ he) p).mpr ((box_iff ..).mp h)⟩

def frameBox (f : Frame) (q : Pt) :=
  let v := f.ax.order q
  let a := f.ax.order f.p
  let b := f.ax.order f.u
  let c := f.ax.order f.v
  bt (2*a.x) (2*b.x) v.x ∧ bt (2*a.y) (2*c.y) v.y ∧ v.z=2*a.z
local macro "frameSimp" : tactic => `(tactic| (simp [frame,frameBox,Axes.order,Move.cut,Move.branch,layout,Layout.u,Layout.top,Layout.X,Layout.Y,
  inBox,bt,wall,dbl] at * <;> omega))
theorem frameBox_eq {k : Int} (hk : 1≤k) (s : Move) (q : Pt) :
    let l := layout k s.branch
    inBox (s.cut l).disk q ↔ frameBox (frame s l) q := by
  cases q; cases s <;> (as_aux_lemma => frameSimp)
theorem sideLengths {k : Int} (hk : 1≤k) (s : Move) :
    let f := frame s (layout k s.branch)
    (f.ax.order f.p).x≠(f.ax.order f.u).x ∧ (f.ax.order f.p).y≠(f.ax.order f.v).y := by
  cases s <;> frameSimp
theorem capCoordinates {k : Int} (s : Move) :
    let f := frame s (layout k s.branch)
    f.sh=.cap → (f.ax.order f.p).y=0 ∧ (f.ax.order f.v).y=3 := by
  cases s <;> frameSimp
theorem tipWalls {k : Int} (hk : 1≤k) (s : Move) (o : Bool) :
    let l := layout k s.branch
    wall s l o (dbl (s.cut l).tips.a) ∧ wall s l o (dbl (s.cut l).tips.b) := by
  cases s <;> cases o <;> (as_aux_lemma => frameSimp)
end
end ReturnGrid
