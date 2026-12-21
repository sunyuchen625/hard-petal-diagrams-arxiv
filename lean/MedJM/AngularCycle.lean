import AngularScheme

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

def mark (w : Word) (b i : ℕ) (g : G) : G := if level w i<b then 1 else g
def enter (n : ℕ) (w : Word) (a : ℕ → G) (b k : ℕ) :=
  mark w b (slot n k) (a (slot n k))
def leave (n : ℕ) (w : Word) (a : ℕ → G) (b k : ℕ) :=
  mark w b (slot n k+1) (a (slot n k))
def step (n : ℕ) (w : Word) (a : ℕ → G) (b k : ℕ) :=
  (enter n w a b k)⁻¹*leave n w a b k
def run (n : ℕ) (w : Word) (a : ℕ → G) (b : ℕ) : ℕ → G
  | 0 => 1
  | k+1 => run n w a b k * step n w a b k
def law (n : ℕ) (w : Word) (a : ℕ → G) :=
  ∀ b, 0<b → b<N n → run n w a b (N n)=1

variable {U D : ℕ → G}

theorem Scheme.blank (s : Scheme n w a b U D) (l : k<N n) : D (2*k+1)=U (2*k+1) := by
  have g := s.cell _ (odd l)
  rw [clear,inv_mul_eq_one] at g;exact g.symm

theorem Scheme.first (s : Scheme n w a b U D) (l : k<N n) :
    D (2*k)=U (2*k)*a (slot n k) := by
  have g := s.cell _ (even l)
  rw [colored,inv_mul_eq_iff_eq_mul] at g;exact g

theorem previous (l : k<N n) :
    ∃ j<N n, prev n (2*k)=2*j+1 := by
  unfold N prev at *
  by_cases g : k=0
  · exact ⟨2*n,by omega,by simp [g];omega⟩
  exact ⟨k-1,by omega,by rw [ite_eq_right (by omega)];omega⟩

theorem Scheme.advance (s : Scheme n w a b U D) (l : k<N n) :
    U (prev n (2*(k+1)))=U (prev n (2*k))*step n w a b k := by
  have p : prev n (2*(k+1))=2*k+1 := by rw [prev,ite_eq_right (by omega)];omega
  have c : prev n (2*k+1)=2*k := by rw [prev,ite_eq_right (by omega)];omega
  have d : D (prev n (2*k))=U (prev n (2*k)) := by
    obtain ⟨j,t,e⟩ := previous l
    rw [e,s.blank t]
  have e : U (prev n (2*k))=U (2*k)*enter n w a b k := by
    unfold enter mark
    split
    · rw [mul_one];apply s.up _ (even l);rwa [outgoing]
    rw [←s.first l,←d];apply s.down _ (even l);rwa [outgoing]
  rw [p,e,step,←mul_assoc,mul_inv_cancel_right]
  unfold leave mark
  split
  · rw [mul_one,←s.up _ (odd l) (by rwa [incoming]),c]
  rw [←s.first l,←s.blank l,←s.down _ (odd l) (by rwa [incoming]),c]

theorem Scheme.closed (s : Scheme n w a b U D) : run n w a b (N n)=1 := by
  have e (k) (l : k≤N n) : U (prev n (2*k))=U (prev n 0)*run n w a b k := by
    induction k with
    | zero => simp [run]
    | succ j ih => rw [s.advance (show j<N n by omega),ih (by omega),run,mul_assoc]
  have m := e (N n) le_rfl
  rw [show prev n (2*N n)=prev n 0 by simp [prev,N];omega] at m
  exact (mul_left_cancel (m.symm.trans (mul_one _).symm))

end
end HardPetal.Angular
