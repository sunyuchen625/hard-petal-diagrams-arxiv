import BoardPhase

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

def jump (n : ℕ) := (n+1)/2
def col (n i : ℕ) := (i*jump n)%n
def cols (n : ℕ) := phase n (fun i => i*jump n) 0
def heights (p : Word) (i : ℕ) : ℝ := p[i%p.length]!

def plate (u v a : ℝ) := flat u v a ∪ pin u a 1 ∪ pin v a 1 ∪ arc (u,a,1) (v,a,1)
def lattice (p : Word) := board p.length (cols p.length) (heights p)
/-- Grid realization of a petal word. A singleton uses the boundary
of a square in a plane since a one-by-one grid would collapse. -/
def diagram (p : Word) := if p.length=1 then plate 0 1 0 else lattice p

variable {p q : Word} {i j n k : ℕ}

theorem poly_diagram (p : Word) : Poly (diagram p) := by
  unfold diagram
  split
  · exact .join (.join (.join (.line ..) (.line ..)) (.line ..)) (.line ..)
  exact poly_board ..

theorem normal (l : 2≤p.length) : diagram p=lattice p :=
  ite_eq_right (by omega)

theorem col_eq (n i : ℕ) : cols n i=(col n i:ℝ) := by simp [col,cols,phase]

theorem col_even (l : n=2*k+1) (h : i≤k) : col n (2*i)=i := by
  have e : jump n=k+1 := by unfold jump;omega
  have f : 2*i*(k+1)=i+i*n := by rw [l];ring
  rw [col,e,f,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]

theorem col_odd (l : n=2*k+1) (h : i<k) : col n (2*i+1)=k+1+i := by
  have e : jump n=k+1 := by unfold jump;omega
  have f : (2*i+1)*(k+1)=k+1+i+i*n := by rw [l];ring
  rw [col,e,f,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]

theorem col_value (l : n=2*k+1) (h : i<n) :
    col n i=if i%2=0 then i/2 else k+1+i/2 := by
  split
  · nth_rw 1 [show i=2*(i/2) by omega]
    exact col_even l (by omega)
  · nth_rw 1 [show i=2*(i/2)+1 by omega]
    exact col_odd l (by omega)

theorem row_col (o : n%2=1) : Row n (cols n) := by
  refine ⟨by simp [col_eq,col],?_⟩
  intro i j a b e
  have l : n=2*(n/2)+1 := by omega
  rw [col_eq,col_eq,Nat.cast_inj,col_value l a,col_value l b] at e
  split_ifs at e <;> omega

theorem row_height (h : IsPetalWord p) : Row p.length (heights p) := by
  refine ⟨by simp [heights],?_⟩
  intro i j a b e
  simp only [heights,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.cast_inj,
    getElem!_pos p i a,getElem!_pos p j b] at e
  exact (List.Nodup.getElem_inj_iff h.nodup).mp e

theorem height_at (h : i<p.length) : heights p i=(p[i]:ℝ) := by
  rw [heights,Nat.mod_eq_of_lt h,getElem!_pos p i h]

theorem level_lt (h : IsPetalWord p) (a : i<p.length) : p[i]<p.length :=
  h.mem_lt (List.getElem_mem a)

theorem height_index (h : IsPetalWord p) (i : ℕ) : p[i%p.length]! < p.length := by
  have t := Nat.mod_lt i h.2.1
  rw [getElem!_pos p _ t];exact level_lt h t

end
end HardPetal.Board
