import BoardCircle
import TorusIdentification

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open ReturnGrid (gridEdge point)
variable {n i : ℕ}

def scaleY (y : Labels) (i : ℕ) := 4*y i

theorem stretch {x y : Labels} {N : ℕ} (r : Row N x) (s : Row N y) :
    Iso (board N x y) (board N x (scaleY y)) := by
  have t : Row N (scaleY y) := by
    refine row_of_order s (by rw [scaleY,scaleY,s.seam]) ?_
    intro i _ j _
    unfold scaleY
    exact (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<4)).symm
  refine dual_iso r s r t (relabel (s.spin_row _) (t.spin_row _) r ?_)
  intro i l j k e
  unfold spin scaleY
  exact mul_lt_mul_of_pos_left e (by norm_num)

theorem match_col (h : 2≤n) (g : i<2*n+1) :
    ((ReturnGrid.col n i : ℤ):ℝ)=cols (2*n+1) i := by
  have t : ReturnGrid.col n i=(((i*(n+1))%(2*n+1):ℕ):ℤ) := by
    rw [ReturnGrid.paperColumns (by omega) (by omega) (by omega)]
    push_cast;rfl
  rw [t,col_eq,col,show jump (2*n+1)=n+1 by unfold jump;omega]
  push_cast;rfl

theorem match_row (h : 2≤n) (g : i<2*n+1) :
    ((ReturnGrid.row n i : ℤ):ℝ)=scaleY (heights (linearWord n)) i := by
  rw [Linear.quarter rfl h g,scaleY,height_at (by rwa [linearWord_length]),linearWord_getElem]
  rfl

theorem segments (h : 2≤n) (g : i<2*n+1) (j : ReturnGrid.Step) :
    ReturnGrid.line (gridEdge n i j)=
    edgesAt (cols (2*n+1)) (scaleY (heights (linearWord n))) i j := by
  have l : Row (2*n+1) (heights (linearWord n)) := by
    simpa using (row_height (linearWord_isPetalWord n))
  have u := row_col (show (2*n+1)%2=1 by omega)
  have b := Nat.mod_lt (i+1) (show 0<2*n+1 by omega)
  cases j <;>
    simp only [ReturnGrid.line,gridEdge,point,step_eq g,match_col h g,match_row h g,
      match_col h b,match_row h b,scaleY,u.closed (i+1) g,l.closed (i+1) g,
      Int.cast_zero,Int.cast_one,edgesAt,post,stop]

theorem actual (h : 2≤n) :
    Iso (diagram (linearWord n)) (range (ReturnGrid.embed n)) := by
  rw [normal (by simp;omega),lattice,linearWord_length]
  have l : Row (2*n+1) (heights (linearWord n)) := by
    simpa using (row_height (linearWord_isPetalWord n))
  refine (stretch (row_col (by omega)) l).trans ?_
  have e : range (ReturnGrid.embed n) =
      board (2*n+1) (cols (2*n+1)) (scaleY (heights (linearWord n))) := by
    ext p
    rw [ReturnGrid.rangeGrid,in_board]
    constructor
    · rintro ⟨⟨⟨i,g⟩,j⟩,m⟩
      exact ⟨i,g,cell_range.mpr ⟨j,by rwa [←segments h g]⟩⟩
    rintro ⟨i,g,m⟩
    obtain ⟨j,v⟩ := cell_range.mp m
    rw [←segments h g] at v
    exact ⟨(⟨i,g⟩,j),v⟩
  rw [e];exact reflexive (poly_board ..)

theorem signed {k : ℕ} (h : 1≤k) (b : ReturnGrid.Branch) :
    let n := if Warp.over b then 2*k else 2*k+1
    let K := Torus.target (2*k+1) (Warp.over b)
    Iso (diagram (linearWord n)) K ∧
    Iso (diagram (linearWord n)) (closed (List.replicate (2*k+1) (Warp.over b))) ∧
    Knot K ∧
    (∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R (diagram (linearWord n)) K) := by
  intro t K
  have e : (ReturnGrid.layout k b).n.toNat=t := by
    cases b <;> simp [t,Warp.over,ReturnGrid.layout] <;> omega
  have u := (Torus.knot_type h b).2.1
  rw [e] at u
  have f := (actual (by unfold t;split <;> omega)).trans u
  refine ⟨f,?_,f.knot (word_knot (linearWord_isPetalWord _)),
    CompactSphere.transfer (compact_poly (poly_diagram _)) f⟩
  rwa [Torus.target,Torus.curve_range] at f

theorem theorem12_knot {k : ℕ} (h : 1≤k) :
    Iso (diagram (linearWord (2*k))) (Torus.target (2*k+1) true) ∧
    Iso (diagram (linearWord (2*k+1))) (Torus.target (2*k+1) false) ∧
    Iso (diagram (linearWord (2*k))) (closed (List.replicate (2*k+1) true)) ∧
    Iso (diagram (linearWord (2*k+1))) (closed (List.replicate (2*k+1) false)) :=
  ⟨(signed h .plus).1,(signed h .minus).1,(signed h .plus).2.1,(signed h .minus).2.1⟩

end
end HardPetal.Board
