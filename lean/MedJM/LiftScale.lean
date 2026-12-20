import JointLevel

namespace HardPetal.Vertical
open AmbientTriangle
noncomputable section

theorem cancel (f : Fibre) (t x y z : ℝ) : f.dn t x y (f.up t x y z)=z :=
  le_antisymm ((f.bwd ..).mp le_rfl) ((f.fwd ..).mp le_rfl)

def Fibre.rev (f : Fibre) : Fibre :=
  ⟨f.dn,f.up,f.bp,f.fp,fun _ _ _ _ _ => (f.bwd ..).symm,fun _ _ _ _ _ => (f.fwd ..).symm⟩

def scaled (a : ℝ) (f : Scalar) (t x y z : ℝ) := f t x y (a*z)/a

theorem scalePL {f : Scalar} (a : ℝ) (v : PL (fun u => f u.1 u.2.1 u.2.2.1 u.2.2.2)) :
    PL (fun u => scaled a f u.1 u.2.1 u.2.2.1 u.2.2.2) := by
  have e : PLMap (fun u : W => (u.1,u.2.1,u.2.2.1,a*u.2.2.2)) :=
    ⟨.time,.x,.y,PL.z.scale _⟩
  simpa only [scaled,div_eq_inv_mul] using (v.pre e).scale a⁻¹

def resize (f : Fibre) {a : ℝ} (h : 0<a) : Fibre where
  up := scaled a f.up
  dn := scaled a f.dn
  fp := scalePL _ f.fp
  bp := scalePL _ f.bp
  fwd t x y z w := by rw [scaled,scaled,div_le_iff₀' h,le_div_iff₀' h,f.fwd]
  bwd t x y z w := by rw [scaled,scaled,le_div_iff₀' h,div_le_iff₀' h,f.bwd]

def Stopped (f : Fibre) :=
  ∀ t x y z, t=0 ∨ 1≤|z| → f.up t x y z=z

theorem Stopped.rev {f : Fibre} (s : Stopped f) : Stopped f.rev := by
  intro t x y z m
  have h := cancel f t x y z
  rw [s _ _ _ _ m] at h
  exact h

theorem Stopped.keep {f : Fibre} (s : Stopped f) {z : ℝ} (h : |z|≤1) (t x y : ℝ) :
    |f.up t x y z| ≤ 1 := by
  rw [abs_le] at h ⊢
  constructor
  · rw [f.bwd]
    exact (s.rev t x y (-1) (.inr (by norm_num))).le.trans h.1
  · rw [f.fwd]
    exact h.2.trans (s.rev t x y 1 (.inr (by norm_num))).ge

/-- One common positive height scale, leaving a full collar free. -/
theorem fit {l : List Strip} (o : Ordered l) :
    ∃ a : ℝ, 0<a ∧ ∃ f : Fibre, Stopped f ∧
      ∀ p, Trace l p → |p.z/a| ≤ 1 ∧ |p.h/a| ≤ 1 ∧ f.up 1 p.x p.y (p.z/a)=p.h/a := by
  obtain ⟨g,hg⟩ := envelope o
  obtain ⟨R,pos,all⟩ := bounded l
  have a : 0<5*R := by linarith
  refine ⟨_,a,resize (compactify R g) a,?_,?_⟩
  · intro t x y z m
    have out : t=0 ∨ (x,y,5*R*z) ∈ exterior R := by
      rcases m with h|h
      · exact .inl h
      · right; right; right
        change 5*R ≤ |5*R*z|
        rw [abs_mul,abs_of_pos a]
        exact le_mul_of_one_le_right a.le h
    change (compactify R g).up t x y (5*R*z)/(5*R)=z
    rw [fixed R g _ _ _ _ out,mul_div_cancel_left₀ _ a.ne']
  · intro p hp
    obtain ⟨_,_,u,v⟩ := all p hp
    rw [abs_div,abs_div,abs_of_pos a,div_le_iff₀ a,div_le_iff₀ a]
    refine ⟨by linarith,by linarith,?_⟩
    change (compactify R g).up 1 p.x p.y (5*R*(p.z/(5*R)))/(5*R)=p.h/(5*R)
    rw [mul_div_cancel₀ _ a.ne']
    exact congrArg (· / (5*R)) (agrees (all p hp) (hg p hp))

end
end HardPetal.Vertical
#print axioms HardPetal.Vertical.fit
