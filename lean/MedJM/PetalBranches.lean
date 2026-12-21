import PetalTriangle

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

def rod (n : ℕ) (d w x : ℝ) : V := (x,w,(x-n)*d)
def apex (n : ℕ) (w : ℝ) : V := (n,w,0)
def leaf (n : ℕ) (y : Labels) (i : ℕ) : V :=
  ((fan n).a i,y i,(fan n).u i)
def root (n : ℕ) (y : Labels) (i : ℕ) : V :=
  ((fan n).b i,y (i+1),(fan n).v i)

def outArm (n : ℕ) (y : Labels) (i : ℕ) :=
  arc (apex n (y i)) (leaf n y i)
def inArm (n : ℕ) (y : Labels) (i : ℕ) :=
  arc (apex n (y (i+1))) (root n y i)

def opposite (x y c : ℝ) := x<c ∧ c<y ∨ y<c ∧ c<x

theorem alternates (h : 1≤n) (l : i<2*n+1) :
    opposite ((fan n).b i) ((fan n).a (i+1)) n := by
  rcases parity l with rfl|⟨u,k,rfl|rfl⟩
  · rw [(axis_top n).2,seam_a h]
    have a := (axis_even (show 0<n by omega)).1
    norm_num at a
    rw [a];right;exact ⟨by positivity,by linarith⟩
  · rw [(axis_even k).2,(axis_odd k).1]
    exact .inl ⟨by exact_mod_cast k,by linarith [Nat.cast_nonneg (α:=ℝ) u]⟩
  right
  rw [(axis_odd k).2,show 2*u+1+1=2*(u+1) by omega]
  refine ⟨?_,by linarith [Nat.cast_nonneg (α:=ℝ) u]⟩
  rcases (show u+1≤n from k).eq_or_lt with e|e
  · rw [e,(axis_top n).1];linarith
  rw [(axis_even e).1];exact_mod_cast e

theorem rod_iff {x z d w : ℝ} (n : ℕ) (p : V) :
    p∈arc (rod n d w x) (rod n d w z) ↔ p.1 ∈ segment ℝ x z ∧ p=rod n d w p.1 := by
  rw [segment_eq_image]
  simp only [mem_image,mem_Icc,rod,interp,stay]
  constructor
  · rintro ⟨r,a,b,rfl⟩
    exact ⟨⟨r,⟨a,b⟩,rfl⟩,by simp [blend];ring⟩
  rintro ⟨⟨r,⟨a,b⟩,g⟩,e⟩
  change blend r x z=p.1 at g
  exact ⟨r,a,b,by rw [←g] at e;exact Eq.trans (by simp [blend];ring) e.symm⟩

theorem bisect {x z d w : ℝ} (n : ℕ) (l : opposite x z n) :
    arc (rod n d w x) (rod n d w z) =
      arc (apex n w) (rod n d w x) ∪ arc (apex n w) (rod n d w z) := by
  rw [show apex n w=rod n d w n by simp [apex,rod]]
  ext p
  simp only [mem_union,rod_iff]
  rcases l with ⟨g,k⟩|⟨g,k⟩
  · rw [segment_symm ℝ (n:ℝ) x,segment_eq_Icc (g.le.trans k.le),segment_eq_Icc g.le,
      segment_eq_Icc k.le];simp only [mem_Icc];grind
  rw [segment_symm ℝ x z,segment_symm ℝ (n:ℝ) z,segment_eq_Icc (g.le.trans k.le),
    segment_eq_Icc g.le,segment_eq_Icc k.le];simp only [mem_Icc];grind

theorem split (h : 1≤n) (l : i<2*n+1) (y : Labels) :
    (fan n).crossing y i = inArm n y i ∪ outArm n y (i+1) :=
  bisect (d:=slope n (i+1)) (w:=y (i+1)) n (alternates h l)

end
end HardPetal.Petal
