import CapRotate

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {f g : Paint} {x z a b c d : ℝ}

def color (f : Paint) (i : ℕ) (r t : ℝ) :=
  blend r (blend t (f.h i) (f.h (i+1))) (blend t (f.l i) (f.r i))

def Tint (n : ℕ) (f g : Paint) (x z a b : ℝ) :=
  ∃ i<2*n+1, ∃ r t, border r t ∧ (z,x-n)=ray n i r t ∧
    a=color f i r t ∧ b=color g i r t

theorem at_center (h : 1≤n) (m : Tint n f g x z a b) (e : ((z,x-n) : Plane)=0) :
    ∃ i≤2*n+1, a=f.h i ∧ b=g.h i := by
  obtain ⟨i,l,r,t,⟨u,_,_,_,k⟩,v,rfl,rfl⟩ := m
  have := le_antisymm (le_of_not_gt (fun a => ray_ne h l a t (v.symm.trans e))) u
  subst r
  rcases k with rfl|c|rfl
  · exact ⟨i,l.le,by simp [color,blend]⟩
  · norm_num at c
  exact ⟨i+1,l,by simp [color,blend]⟩

theorem tint_le (h : 1≤n) (s : Sorted n g.h f.h)
    (m : Tint n f g x z a b) (l : Tint n f g x z c d) : a≤c ↔ b≤d := by
  by_cases e : ((z,x-n) : Plane)=0
  · obtain ⟨i,g,k,p⟩ := at_center h m e
    obtain ⟨j,t,w,r⟩ := at_center h l e
    rw [k,p,w,r];exact s i g j t
  obtain ⟨i,hi,r,t,⟨u,_,y,o,_⟩,v,rfl,rfl⟩ := m
  obtain ⟨j,hj,k,w,⟨u',_,y',o',_⟩,v',rfl,rfl⟩ := l
  have p : 0<r := u.lt_of_ne (by rintro rfl;exact e (v.trans (ray_zero ..)))
  have q : 0<k := u'.lt_of_ne (by rintro rfl;exact e (v'.trans (ray_zero ..)))
  obtain ⟨rfl,rfl,rfl⟩ := radial h hi hj p q y o y' o' (v.symm.trans v')
  simp

theorem tint_safe (h : 1≤n) (s : Sorted n g.h f.h) : Warp.Safe (Tint n f g) := by
  intro x z a b c d l k
  exact ⟨(tint_le h s l k).mp,fun t => lt_of_not_ge fun e =>
    (not_le_of_gt t) ((tint_le h s k l).mpr e)⟩

end
end HardPetal.Petal.Fill
