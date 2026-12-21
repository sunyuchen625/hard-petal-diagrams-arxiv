import BoardDual

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {A : Set V}
def shift (c d : ℝ) (v : V) : V := (v.1+c*v.2.1+d,v.2)
def shifty (c d : ℝ) (v : V) : V := (v.1,v.2.1+c*v.1+d,v.2.2)

def lineMap (f : V → V) := ∀ p q, f '' arc p q = arc (f p) (f q)

theorem linear (f : V → V)
    (g : ∀ a b c d e s r : ℝ,
      f (blend r a d,blend r b e,blend r c s)=
       (blend r (f (a,b,c)).1 (f (d,e,s)).1,
        blend r (f (a,b,c)).2.1 (f (d,e,s)).2.1,
        blend r (f (a,b,c)).2.2 (f (d,e,s)).2.2)) :
    lineMap f := by
  rintro ⟨a,b,c⟩ ⟨d,e,s⟩
  ext w; rw [arc,arc,segment_eq_image,segment_eq_image,image_image]
  apply exists_congr
  intro r
  change (_ ∧ f (blend r a d,blend r b e,blend r c s)=w) ↔ _
  rw [g]
  rfl

theorem linear_poly {f : V → V} (e : lineMap f) (p : Poly A) : Poly (f '' A) := by
  induction p with
  | empty => rw [image_empty];exact .empty
  | line u v => rw [e];exact .line ..
  | join _ _ i j => rw [image_union];exact i.join j

theorem shift_linear (c d : ℝ) : lineMap (shift c d) := by
  apply linear;intros;simp [shift,blend];ring

theorem shifty_linear (c d : ℝ) : lineMap (shifty c d) := by
  apply linear;intros;simp [shifty,blend];ring

theorem translateX (c d : ℝ) (p : Poly A) : Iso A (shift c d '' A) := by
  refine Wires.iso (d:=.X) (P:=fun y _ x w => w=x+c*y+d) ?_ ?_
  · induction p with
    | empty => rw [image_empty];exact .empty
    | @line a b =>
      rw [shift_linear]
      obtain ⟨a,i,t⟩ := a
      obtain ⟨u,v,w⟩ := b
      simp only [shift]
      apply Wires.X;intros;unfold blend;ring
    | join _ _ i j => rw [image_union];exact i.join j
  rintro _ _ _ _ _ _ rfl rfl
  exact ⟨fun h => by linarith,fun h => by linarith⟩

theorem translateY (c d : ℝ) (p : Poly A) : Iso A (shifty c d '' A) := by
  refine Wires.iso (d:=.Y) (P:=fun x _ y w => w=y+c*x+d) ?_ ?_
  · induction p with
    | empty => rw [image_empty];exact .empty
    | @line a b =>
      rw [shifty_linear]
      obtain ⟨a,i,t⟩ := a
      obtain ⟨u,v,w⟩ := b
      simp only [shifty]
      apply Wires.Y;intros;unfold blend;ring
    | join _ _ i j => rw [image_union];exact i.join j
  rintro _ _ _ _ _ _ rfl rfl
  exact ⟨fun h => by linarith,fun h => by linarith⟩

def quarter (p : V) : V := (p.2.1,-p.1,p.2.2)
def rev (c : ℝ) (p : V) : V := (c-p.1,c-p.2.1,p.2.2)

theorem rotate90 (p : Poly A) : Iso A (quarter '' A) := by
  have a := linear_poly (shift_linear 1 0) p
  have b := linear_poly (shifty_linear (-1) 0) a
  have g := (translateX _ _ p).trans ((translateY _ _ a).trans (translateX 1 0 b))
  rw [image_image,image_image] at g
  have d : (fun x => shift 1 0 (shifty (-1) 0 (shift 1 0 x))) = quarter := by
    funext x;simp [shift,shifty,quarter]
  rwa [d] at g

theorem rotate180 (c : ℝ) (p : Poly A) : Iso A (rev c '' A) := by
  have k : lineMap quarter := by apply linear;intros;simp [quarter,blend];ring
  have a := linear_poly k p
  have b := linear_poly k a
  have f := linear_poly (shift_linear 0 c) b
  have g := (rotate90 p).trans ((rotate90 a).trans
    ((translateX _ _ b).trans (translateY 0 c f)))
  rw [image_image,image_image,image_image] at g
  have d : (fun x => shifty 0 c (shift 0 c (quarter (quarter x))))=rev c := by
    funext x;simp [shift,shifty,quarter,rev];constructor <;> ring
  rwa [d] at g

end
end HardPetal.Board
