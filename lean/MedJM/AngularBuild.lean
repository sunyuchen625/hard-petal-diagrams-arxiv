import AngularCycle

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

def interpolate (x y : ℕ → G) (i : ℕ) := if i%2=0 then x (i/2) else y (i/2)

omit [Group G] in
theorem left (x y : ℕ → G) (k : ℕ) : interpolate x y (2*k)=x k := by simp [interpolate]
omit [Group G] in
theorem right (x y : ℕ → G) (k : ℕ) : interpolate x y (2*k+1)=y k := by
  rw [interpolate,ite_eq_right (by omega),show (2*k+1)/2=k by omega]

omit [Group G] in
theorem before (x z : ℕ → G) (e : z (N n)=z 0) (k : ℕ) :
    interpolate x (fun j => z (j+1)) (prev n (2*k))=z k := by
  by_cases d : k=0
  · rw [d,show prev n (2*0)=2*(2*n)+1 by simp [prev];omega,right]
    exact e
  rw [show prev n (2*k)=2*(k-1)+1 by rw [prev,ite_eq_right (by omega)];omega,right,
    Nat.sub_add_cancel (by omega)]

theorem build (e : run n w a b (N n)=1) : ∃ U D, Scheme n w a b U D := by
  let z := run n w a b
  let x := fun k => z k*(enter n w a b k)⁻¹
  let y := fun k => x k*a (slot n k)
  let r := fun k => z (k+1)
  have t : z (N n)=z 0 := e
  have inc (k : ℕ) : r k=x k*leave n w a b k := by
    simp only [x,r,z,run,step,mul_assoc]
  have c (k : ℕ) : prev n (2*k+1)=2*k := by rw [prev,ite_eq_right (by omega)];omega
  refine ⟨interpolate x r,interpolate y r,?_,?_,?_⟩
  · intro i l
    obtain ⟨k,_,rfl|rfl⟩ := parity l
    · rw [left,left,colored];exact inv_mul_cancel_left ..
    rw [right,right,clear,inv_mul_cancel]
  · intro i l g
    obtain ⟨k,_,rfl|rfl⟩ := parity l
    · rw [outgoing] at g
      rw [before x z t,left];simp [x,enter,mark,g]
    rw [incoming] at g
    rw [c,left,right,inc];simp [leave,mark,g]
  intro i l g
  obtain ⟨k,_,rfl|rfl⟩ := parity l
  · rw [outgoing] at g
    rw [before y z t,left];simp [y,x,enter,mark,g,mul_assoc]
  rw [incoming] at g
  rw [c,left,right,inc];simp [y,leave,mark,g]

end
end HardPetal.Angular
