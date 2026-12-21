import DrawingBend

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Four
open FigureEight
open Board

def cols' : Word := [4,2,5,1,6,3,0]
def X (i : ℕ) : ℕ := cols'[i%7]!
def Y (i : ℕ) : ℕ := target[i%7]!

def displaced (i : ℕ) := phase 7 (fun j => j*jump 7) 4 i

theorem pass : Pass 7 displaced (heights cols') (heights target) := by
  have e : ∀ i j : Fin 7, (i.val*4+4)%7 < (j.val*4+4)%7 →
      X j.val < X i.val → i.val=1 ∧ j.val=3 := by decide +kernel
  intro i u j v r l
  have a : (i*4+4)%7 < (j*4+4)%7 := by
    change (((i*4+4)%7:ℕ):ℝ)<(((j*4+4)%7:ℕ):ℝ) at r
    exact_mod_cast r
  have b : X j < X i := by
    change (X j:ℝ)<(X i:ℝ) at l
    exact_mod_cast l
  obtain ⟨rfl,rfl⟩ := (show i=1 ∧ j=3 from e ⟨i,u⟩ ⟨j,v⟩ a b)
  change separate ((2:ℕ):ℝ) (↑(4:ℕ)) (↑(1:ℕ)) (↑(6:ℕ))
  norm_num [separate,outside]

theorem yrow : Row 7 (heights target) :=
  row_height ((isPetalWordB_true_iff target).mp (by decide))

theorem xrow : Row 7 (heights cols') :=
  row_height ((isPetalWordB_true_iff cols').mp (by decide))

def slab (i : ℕ) : Lines :=
  runE (X i) (X (i+1)) (Y (i+1)) 0 ++ [railE (X i) (8*Y i) (8*Y (i+1))]

def original : Lines := (List.range 7).flatMap slab

theorem piece (i : ℕ) :
    shape (slab i)=Strand.piece (heights cols') (scaleY (heights target)) i := by
  rw [slab,append,run_eq,tail,line_rail]
  change bar (↑(X i:ℤ)) (↑(X (i+1):ℤ)) (4*↑(Y (i+1):ℤ)) (↑(0:ℤ)) ∪ _ =
    bar (↑(X i)) (↑(X (i+1))) (4*↑(Y (i+1))) 0 ∪
      rail (↑(X i)) 1 (4*↑(Y i)) (4*↑(Y (i+1)))
  push_cast
  ring_nf

theorem grid : Iso (diagram target) (shape original) := by
  have t : shape original=board 7 (heights cols') (scaleY (heights target)) := by
    ext p
    rw [Strand.regroup xrow (by rw [scaleY,scaleY,yrow.seam])]
    simp only [←piece,shape_mem,original,List.mem_flatMap,List.mem_range]
    grind
  have g := row_col (show 7%2=1 by decide)
  rw [t,normal (by decide)]
  exact (phases (by decide) g yrow 4).trans
    ((exchange (phase_row g 4) xrow yrow pass).trans (stretch xrow yrow))

end Four
end HardPetal.Drawing
