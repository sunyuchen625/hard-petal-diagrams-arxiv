import BoardPieces

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

abbrev Labels := ℕ → ℝ
abbrev slots (n : ℕ) := Set.Iio n

structure Row (n : ℕ) (x : Labels) : Prop where
  seam : x n=x 0
  uniq : ∀ {i j}, i<n → j<n → x i=x j → i=j

variable {n i j : ℕ} {x y : Labels}

theorem Row.of_succ (r : Row n x) (a : i<n) (b : j<n) (e : x (i+1)=x (j+1)) :
    i=j := by
  rcases (show i+1≤n from a).eq_or_lt with t|t <;>
    rcases (show j+1≤n from b).eq_or_lt with u|u
  · omega
  · rw [t,r.seam] at e
    have := r.uniq (by omega : 0<n) u e
    omega
  · rw [u,r.seam] at e
    have := r.uniq t (by omega : 0<n) e
    omega
  · have := r.uniq t u e
    omega

theorem Row.succ (r : Row n x) (a : i<n) (b : j<n) (e : x i=x j) :
    x (i+1)=x (j+1) := by rw [r.uniq a b e]

theorem pred (a : i<n) :
    ∃ j<n, ∀ z : Labels, Row n z → z (j+1)=z i := by
  by_cases k : i=0
  · exact ⟨n-1,by omega,fun _ h => by rw [show n-1+1=n by omega,k,h.seam]⟩
  exact ⟨i-1,by omega,fun _ _ => by rw [show i-1+1=i by omega]⟩

theorem next (a : i<n) :
    ∃ j<n, ∀ z : Labels, Row n z → z (i+1)=z j := by
  rcases (show i+1≤n from a).eq_or_lt with t|t
  · exact ⟨0,by omega,fun _ h => by rw [t,h.seam]⟩
  exact ⟨i+1,t,fun _ _ => rfl⟩

def cell (x y : Labels) (i : ℕ) (h : ℝ) :=
  top (x i) (y i) (y (i+1)) h ∪ flat (x i) (x (i+1)) (y (i+1))

def tier (n : ℕ) (x y h : Labels) :=
  ⋃ i∈slots n, cell x y i (h i)

def board (n : ℕ) (x y : Labels) := tier n x y (fun _ => 1)

theorem in_board {p : V} :
    p∈board n x y ↔ ∃ i<n, p∈cell x y i 1 := by simp [board,tier,slots]

theorem poly_cell (x y : Labels) (i : ℕ) (h : ℝ) : Poly (cell x y i h) :=
  .join (poly_top ..) (.line ..)

theorem poly_board (n : ℕ) (x y : Labels) : Poly (board n x y) :=
  Poly.finite (Set.finite_Iio _) (fun _ _ => poly_cell ..)

theorem compact_poly {A : Set V} (p : Poly A) : IsCompact A := by
  induction p with
  | empty => exact isCompact_empty
  | line a b => rw [arc,segment_eq_image]; apply isCompact_Icc.image; fun_prop
  | join _ _ i j => exact i.union j

theorem reflexive {A : Set V} (p : Poly A) : Iso A A :=
  (p.fixed (d:=.Z) (P:=fun _ _ z h => z=h) (fun _ _ _ _ => rfl)).iso
    (by rintro _ _ _ _ _ _ rfl rfl; exact ⟨id,id⟩)

end
end HardPetal.Board
