import FrequencyBase

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


def next (u n : ℕ) (x y : Dig) :=
  eqN u (plusBit u x) y ||| (eqN u (plusBit u x) (digit u n) &&& eqN u y [])

def heads (u n : ℕ) : Matrix → ℕ
  | x::y::_ => next u n x y ||| next u n y x
  | _ => 0

def gaps (u : ℕ) (p : Matrix) :=
  someMask (fun j => heads u p.length (cut j p)) (List.range p.length)

theorem next_iff (h : on u i) (n : ℕ) (x y : Dig) :
    on (next u n x y) i ↔ Suc n (num i x) (num i y) := by
  simp only [next,on_or,on_and,on_eqN h,num_plus,bit_true h,num_digit h,Suc,num]

theorem heads_iff (h : on u i) (n : ℕ) (p : Matrix) :
    on (heads u n p) i ↔
    ∃ x y l, row i p=x::y::l ∧ adj n x y := by
  rcases p with _|⟨x,_|⟨y,t⟩⟩ <;> simp [heads,row,next_iff h,adj]

theorem reduced (l : 0<p.length) {P : Word → Prop} :
    (∃ q, CyclicEq p q ∧ P q) ↔ ∃ j<p.length, P (rotPos j p) := by
  constructor
  · rintro ⟨_,⟨j,rfl⟩,u⟩
    exact ⟨j%p.length,Nat.mod_lt _ (by omega),by rwa [rotPos_mod]⟩
  rintro ⟨j,_,e⟩
  exact ⟨_,⟨j,rfl⟩,e⟩

theorem gaps_iff (h : on u i) (p : Matrix) (l : 0<p.length) :
    on (gaps u p) i ↔ ¬Free (row i p) := by
  simp only [gaps,on_some,List.mem_range,heads_iff h,row_cut]
  constructor
  · rintro ⟨j,_,x,y,t,e,g⟩ a
    exact a _ _ (.inl ⟨t,j,e⟩) (by rwa [row_len])
  intro k
  unfold Free at k
  push Not at k
  obtain ⟨x,y,o,g,_⟩ := k
  rw [row_len] at g
  have step {x y : ℕ} (a : edge (row i p) x y) (b : adj p.length x y) :
      ∃ j<p.length, ∃ x y l, rotPos j (row i p)=x::y::l ∧ adj p.length x y := by
    obtain ⟨t,j,v⟩ := a
    exact ⟨j%p.length,Nat.mod_lt _ l,x,y,t,by
      rw [←row_len (i:=i) p,rotPos_mod];exact v,b⟩
  exact o.elim (fun a => step a g) (fun a => step a (Or.symm g))

end PetalProbability.Frequency
