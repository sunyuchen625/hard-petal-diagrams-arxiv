import StarAxis

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

def Uniform (f : V → V) := ∀ A B, f '' arc A B=arc (f A) (f B)

theorem uniform {f : V → V}
    (h : ∀ (r : ℝ) (A B : V), f ((1-r) • A + r • B) = (1-r) • f A + r • f B) :
    Uniform f := by
  intro x y
  rw [arc,arc,segment_eq_image,segment_eq_image,image_image]
  exact image_congr fun t _ => h t x y

theorem Uniform.comp {f g : V → V} (p : Uniform f) (q : Uniform g) :
    Uniform (g ∘ f) := by
  intro x y
  rw [image_comp,p x y,q (f x) (f y)]
  rfl

theorem Uniform.poly {f : V → V} (p : Uniform f) (h : Poly U) : Poly (f '' U) := by
  induction h with
  | empty => rw [image_empty];exact .empty
  | line x y => rw [p x y];exact .line ..
  | join _ _ i j => rw [image_union];exact i.join j

def sx (c : ℝ) (p : V) : V := (p.1+c*p.2.2,p.2)
def sz (c : ℝ) (p : V) : V := (p.1,p.2.1,p.2.2+c*p.1)

theorem sx_line (c : ℝ) : Uniform (sx c) := by
  apply uniform
  intro r A B
  ext <;> simp [sx]; ring

theorem sz_line (c : ℝ) : Uniform (sz c) := by
  apply uniform
  intro r A B
  ext <;> simp [sz]; ring

theorem sx_iso (c : ℝ) (h : Poly U) : Iso U (sx c '' U) := by
  refine Wires.iso (d:=.X) (P:=fun _ z x u => u=x+c*z) ?_ ?_
  · induction h with
    | empty => rw [image_empty];exact .empty
    | join _ _ i j => rw [image_union];exact i.join j
    | line a b =>
      rw [sx_line c a b]
      exact Wires.X (fun r _ _ => by dsimp [sx,blend];ring)
  rintro _ _ _ _ _ _ rfl rfl
  exact ⟨fun v => add_le_add_left v _,fun v => add_lt_add_left v _⟩

theorem sz_iso (c : ℝ) (h : Poly U) : Iso U (sz c '' U) := by
  refine Wires.iso (d:=.Z) (P:=fun x _ z u => u=z+c*x) ?_ ?_
  · induction h with
    | empty => rw [image_empty];exact .empty
    | join _ _ i j => rw [image_union];exact i.join j
    | line a b =>
      rw [sz_line c a b]
      exact Wires.Z (fun r _ _ => by dsimp [sz,blend];ring)
  rintro _ _ _ _ _ _ rfl rfl
  exact ⟨fun v => add_le_add_left v _,fun v => add_lt_add_left v _⟩


end
end HardPetal.Petal.Fill.Star
