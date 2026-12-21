import BoardOrigin

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

def flip (v : V) : V := (v.2.1,v.1,1-v.2.2)

@[simp] theorem flip_flip (x : V) : flip (flip x)=x := by simp [flip]

def transpose : Chart :=
  ⟨⟨⟨flip,flip,flip_flip,flip_flip⟩,by unfold flip;fun_prop,by unfold flip;fun_prop⟩,
   ⟨PL.time,PL.y,PL.x,(PL.c 1).sub PL.z⟩,⟨PL.time,PL.y,PL.x,(PL.c 1).sub PL.z⟩⟩

theorem flip_arc (p q : V) :
    flip '' arc p q = arc (flip p) (flip q) := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨d,e,f⟩ := q
  have g (r : ℝ) : flip (blend r a d,blend r b e,blend r c f)=
      (blend r b e,blend r a d,blend r (1-c) (1-f)) := by simp [flip,blend];ring
  ext w
  constructor
  · rintro ⟨x,m,rfl⟩
    obtain ⟨r,l,h,rfl⟩ := interp.mp m
    exact interp.mpr ⟨r,l,h,(g r).symm⟩
  intro h
  obtain ⟨r,l,k,rfl⟩ := interp.mp (show w∈arc (b,a,1-c) (e,d,1-f) from h)
  exact ⟨_,interp.mpr ⟨r,l,k,rfl⟩,g r⟩

theorem flip_pin (x y : ℝ) : flip '' pin x y 1=pin y x 1 := by
  rw [pin,flip_arc]
  simp only [flip,sub_zero,sub_self]
  exact segment_symm ..

theorem flip_twice (A : Set V) : flip '' (flip '' A)=A := by
  rw [image_image];simp

variable {n i : ℕ} {x y : Labels}
theorem front (s : Row n y) (h : i<n) : spin n y 1 i=y (i+1) := s.closed _ h

theorem transpose_le (r : Row n x) (s : Row n y) :
    flip '' board n x y ⊆ board n (spin n y 1) x := by
  rintro _ ⟨p,m,rfl⟩
  obtain ⟨i,l,h⟩ := in_board.mp m
  have u : flip p∈ flip '' cell x y i 1 := ⟨_,h,rfl⟩
  simp only [cell,top,image_union,flip_pin] at u
  simp only [flat,rail,flip_arc,flip,sub_zero,sub_self] at u
  obtain ⟨j,t,k⟩ := pred l
  have a : spin n y 1 (j+1)=y (i+1) := by rw [k _ (s.spin_row _),front s l]
  rw [in_board]
  rcases u with (((h|h)|h)|h)
  · use j,t
    rw [cell,front s t,k _ r,k _ s]
    exact .inl (.inr h)
  · use j,t
    rw [cell,front s t,k _ r,k _ s,a]
    exact .inr h
  · use i,l
    rw [cell,front s l]
    exact .inl (.inl (.inl h))
  · use i,l
    rw [cell,front s l]
    exact .inl (.inl (.inr h))

theorem dual (r : Row n x) (s : Row n y) :
    flip '' board n x y=board n (spin n y 1) x := by
  have e := transpose_le (s.spin_row 1) r
  rw [rotate r s] at e
  refine le_antisymm (transpose_le r s) ?_
  simpa only [flip_twice] using Set.image_mono (f:=flip) e

theorem dual_iso {X Y : Labels} (r : Row n x) (s : Row n y) (t : Row n X) (w : Row n Y)
    (h : Iso (board n (spin n y 1) x) (board n (spin n Y 1) X)) :
    Iso (board n x y) (board n X Y) := by
  have g := h.transport (compact_poly (poly_board ..)) transpose
  change Iso (flip '' _) (flip '' _) at g
  rwa [←dual r s,←dual t w,flip_twice,flip_twice] at g

end
end HardPetal.Board
