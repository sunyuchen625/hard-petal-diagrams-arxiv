import PetalBranches

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

def petal (n : ℕ) (y : Labels) (i : ℕ) :=
  outArm n y i ∪ (fan n).rim y i ∪ inArm n y i

def display (n : ℕ) (y : Labels) := ⋃ i∈slots (2*n+1), petal n y i

theorem closed (h : 1≤n) (s : Row (2*n+1) y) :
    outArm n y (2*n+1)=outArm n y 0 := by
  rw [outArm,outArm,leaf,leaf,seam_a h,seam_u h,s.seam]

theorem trace (h : 1≤n) (s : Row (2*n+1) y) :
    (fan n).shape (2*n+1) y=display n y := by
  ext p
  simp only [Fan.shape,display,slots,mem_iUnion,mem_Iio,petal,mem_union]
  constructor
  · rintro ⟨i,l,v⟩
    rw [split h l,mem_union] at v
    rcases v with a|a|a
    · exact ⟨i,l,.inl (.inr a)⟩
    · exact ⟨i,l,.inr a⟩
    rcases (show i+1≤2*n+1 from l).eq_or_lt with e|e
    · rw [e,closed h s] at a
      exact ⟨0,by omega,.inl (.inl a)⟩
    exact ⟨i+1,e,.inl (.inl a)⟩
  rintro ⟨i,l,(a|a)|a⟩
  · by_cases e : i=0
    · subst i
      rw [←closed h s] at a
      exact ⟨2*n,by omega,.inr (by rw [split h (by omega)];exact .inr a)⟩
    exact ⟨i-1,by omega,.inr (by
      rw [split h (by omega)]
      exact .inr (by rwa [Nat.sub_add_cancel (by omega : 1≤ i)]) )⟩
  · exact ⟨i,l,.inl a⟩
  exact ⟨i,l,.inr (by rw [split h l];exact .inl a)⟩

def border (r t : ℝ) := 0≤r ∧ r≤1 ∧ 0≤t ∧ t≤1 ∧ (t=0 ∨ r=1 ∨ t=1)
def outline (n i : ℕ) : Set Plane := {p | ∃ r t, border r t ∧ p=ray n i r t}

theorem on_rim (n i : ℕ) (y : Labels) (p : V) :
    p∈(fan n).rim y i ↔ ∃ t, 0≤t ∧ t≤1 ∧
      proj n p=ray n i 1 t ∧ p.2.1=blend t (y i) (y (i+1)) := by
  obtain ⟨x,w,z⟩ := p
  simp only [Fan.rim,interp,proj,ray,tip,Fan.outerX,Fan.outerZ,one_mul,Prod.mk.injEq,
    sub_left_inj]
  grind

theorem ray_at (n : ℕ) (w x z : ℝ) (p : V) :
    p∈arc (apex n w) (x,w,z) ↔ ∃ r, 0≤r ∧ r≤1 ∧
      proj n p=(r*z,r*(x-n)) ∧ p.2.1=w := by
  rw [apex,interp]
  simp only [stay]
  constructor
  · rintro ⟨r,l,k,rfl⟩
    exact ⟨r,l,k,by simp [proj,blend];ring,rfl⟩
  rintro ⟨r,l,k,g,f⟩
  obtain ⟨a,b,c⟩ := p
  simp only [proj,Prod.mk.injEq] at g f
  exact ⟨r,l,k,by simp only [Prod.mk.injEq,blend];constructor;linarith;constructor <;> linarith⟩

end
end HardPetal.Petal
