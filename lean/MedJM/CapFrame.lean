import CapFamily

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

/-- In the crossing plane rescale and translate both coordinates.
This frame has no effect on the height coordinate. -/
structure Frame where
  x : ℝ
  z : ℝ
  scale : ℝ
  pos : 0<scale

def Frame.apply (f : Frame) (a : V) : V :=
  (f.x+f.scale*a.1,a.2.1,f.z+f.scale*a.2.2)

def Frame.id : Frame := ⟨0,0,1,zero_lt_one⟩

@[simp] theorem Frame.id_apply (p : V) : Frame.id.apply p=p := by
  simp [Frame.id, Frame.apply]

private theorem zoom (c s r x y : ℝ) :
    blend r (c+s*x) (c+s*y)=c+s*blend r x y := by unfold blend;ring

theorem Frame.segment (f : Frame) (x y : V) :
    f.apply '' arc x y=arc (f.apply x) (f.apply y) := by
  ext p
  rcases x with ⟨x,a,u⟩
  rcases y with ⟨y,b,v⟩
  simp only [mem_image,interp,Frame.apply,zoom]
  constructor
  · rintro ⟨_,⟨r,l,j,rfl⟩,rfl⟩
    exact ⟨r,l,j,rfl⟩
  rintro ⟨r,l,j,rfl⟩
  exact ⟨_,⟨r,l,j,rfl⟩,rfl⟩

def Frame.horizontal (f : Frame) (p : V) : V := (f.x+f.scale*p.1,p.2)

theorem Frame.horizontal_arc (f : Frame) (x y : V) :
    f.horizontal '' arc x y=arc (f.horizontal x) (f.horizontal y) := by
  ext p
  rcases x with ⟨x,a,u⟩
  rcases y with ⟨y,b,v⟩
  simp only [mem_image,interp,horizontal,zoom]
  constructor
  · rintro ⟨_,⟨r,l,j,rfl⟩,rfl⟩
    exact ⟨r,l,j,rfl⟩
  rintro ⟨r,l,j,rfl⟩
  exact ⟨_,⟨r,l,j,rfl⟩,rfl⟩

theorem Frame.poly (f : Frame) (a : Poly F) : Poly (f.apply '' F) := by
  induction a with
  | empty => rw [image_empty];exact .empty
  | line x y => rw [f.segment];exact .line ..
  | join _ _ i j => rw [image_union];exact i.join j

theorem Frame.iso (f : Frame) (a : Poly F) : Iso F (f.apply '' F) := by
  have w : Wires .X (fun _ _ t u => u=f.x+f.scale*t) F (f.horizontal '' F) := by
    induction a with
    | empty => rw [image_empty]; exact .empty
    | join _ _ i j => rw [image_union];exact i.join j
    | line x y =>
      rcases x with ⟨x,a,u⟩
      rcases y with ⟨y,b,v⟩
      rw [f.horizontal_arc]
      exact Wires.X (fun r _ _ => zoom ..)
  have u : Wires .Z (fun _ _ t u => u=f.z+f.scale*t) (f.horizontal '' F) (f.apply '' F) := by
    clear w
    induction a with
    | empty => rw [image_empty,image_empty];exact .empty
    | join _ _ i j => rw [image_union,image_union];exact i.join j
    | line x y =>
      rcases x with ⟨x,a,u⟩
      rcases y with ⟨y,b,v⟩
      rw [f.segment]
      rw [f.horizontal_arc]
      exact Wires.Z (fun r _ _ => zoom ..)
  have s (c : ℝ) : Warp.Safe (fun _ _ t u => u=c+f.scale*t) := by
    rintro _ _ x _ y _ rfl rfl
    exact ⟨fun t => add_le_add_right (mul_le_mul_of_nonneg_left t f.pos.le) _,
      fun t => add_lt_add_right (mul_lt_mul_of_pos_left t f.pos) _⟩
  exact (w.iso (s _)).trans (u.iso (s _))

end
end HardPetal.Petal.Fill
