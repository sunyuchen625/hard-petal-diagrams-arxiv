import SpaceDoubling
import GridConclusions

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

def twice (v : V) : V := (v.1,2*v.2.1,v.2.2)

theorem twice_line : Board.lineMap twice := by
  apply Board.linear
  intros; simp [twice,blend];ring

theorem dilate (p : Poly A) : Iso A (twice '' A) := by
  refine Wires.iso (d:=.Y) (P:=fun _ _ y w => w=2*y) ?_ ?_
  · induction p with
    | empty => rw [image_empty];exact .empty
    | @line a b =>
      rw [twice_line]
      obtain ⟨x,y,z⟩ := a
      obtain ⟨u,v,w⟩ := b
      simp only [twice]
      apply Wires.Y;intros;unfold blend;ring
    | join _ _ i j => rw [image_union];exact i.join j
  rintro _ _ _ _ _ _ rfl rfl
  exact ⟨fun h => by linarith,fun h => by linarith⟩

def bend (x a b l r : ℝ) :=
  rail x 1 a l ∪ Gate.bridge x l r ∪ rail x 1 r b

theorem around {x a b l r : ℝ} (h : l<a) (g : a+4≤b) (k : b<r)
    (p : Poly A) (q : ∀ y z, (x,y,z)∈A → z<1 ∨ z=1 ∧ (y=a ∨ y=b)) :
    Iso (A∪rail x 1 a b) (A∪bend x a b l r) := by
  let m : Gate := ⟨x,2*a,2*b,2*l,2*r,by linarith,by linarith,by linarith⟩
  have s : m.clear (twice '' A) := by
    rintro y z ⟨⟨u,v,w⟩,t,e⟩
    change (u,2*v,w)=(x,y,z) at e
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    change w<1 ∨ w=1 ∧ (2*v=2*a ∨ 2*v=2*b)
    rcases q _ _ t with c|⟨c,rfl|rfl⟩ <;> simp [*]
  have t := m.around (Board.linear_poly twice_line p) s
  have v : Poly (bend x a b l r) :=
    .join (.join (.line ..) (.join (.join (.line ..) (.line ..)) (.line ..))) (.line ..)
  refine (dilate (p.join (.line ..))).trans (Iso.trans ?_ (dilate (p.join v)).symm)
  simp only [bend,Gate.bridge,rail,image_union,twice_line _ _]
  exact t

end
end HardPetal.Strand
