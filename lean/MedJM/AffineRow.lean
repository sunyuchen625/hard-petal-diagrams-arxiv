import AffineCentered

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

variable {R : Type} [Field R] {z : ℕ → Aff R}
abbrev Vec (R : Type) := ℕ → R
abbrev Dual (R : Type) [Field R] := Vec R →ₗ[R] R

def delta (i : ℕ) : Vec R := fun j => if i=j then 1 else 0

def functional (z : ℕ → Aff R) (n : ℕ) : Dual R where
  toFun x := ∑ i ∈ Finset.range (N n), x i*(z i).offset
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum,mul_assoc]

theorem unit_eval (z : ℕ → Aff R) (l : i<N n) : functional z n (delta i)=(z i).offset := by
  change ∑ j ∈ Finset.range (N n), delta i j*(z j).offset=(z i).offset
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr l)]
  · simp [delta]
  intro j _ g;simp [delta,Ne.symm g]

def letter (m r : R) (w : Word) (b i : ℕ) : R × R :=
  if level w i<b then
    if level w (i+1)<b then (1,0) else (m,1)
  else if level w (i+1)<b then (r,-r) else (1,0)

def row (m r : R) (n : ℕ) (w : Word) (b : ℕ) : ℕ → R × Vec R
  | 0 => (1,0)
  | j+1 =>
    let u := row m r n w b j
    let i := slot n j
    let t := letter m r w b i
    (u.1*t.1,(u.1*t.2) • delta i+u.2)

theorem read_step (m r : R) (g : ((z (slot n k)).slope:R)=m)
    (t : ((z (slot n k)).slope⁻¹:Rˣ).val=r) :
    ((step n w z b k).slope:R)=(letter m r w b (slot n k)).1 ∧
    (step n w z b k).offset=(letter m r w b (slot n k)).2*(z (slot n k)).offset := by
  unfold step enter leave mark letter
  split_ifs <;> simp
  · exact ⟨rfl,rfl⟩
  · exact g
  · exact ⟨t,by rw [←neg_mul,←t];rfl⟩
  exact ⟨rfl,rfl⟩

theorem row_eval (f : Legal w n) (l : law n w z) (m r : R)
    (g : ((z 0).slope:R)=m) (t : ((z 0).slope⁻¹:Rˣ).val=r) (b k : ℕ) :
    ((run n w z b k).slope:R)=(row m r n w b k).1 ∧
      (run n w z b k).offset=functional z n (row m r n w b k).2 := by
  induction k with
  | zero => rw [run,row];exact ⟨rfl,(map_zero _).symm⟩
  | succ k ih =>
    have v : (z (slot n k)).slope=(z 0).slope := uniform f slope l (inside n k)
    obtain ⟨c,d⟩ := read_step (w:=w) (b:=b) (z:=z) (n:=n) (k:=k) m r
      (by rwa [v]) (by rwa [v])
    rw [run,row]
    constructor
    · change ((run n w z b k).slope:R)*((step n w z b k).slope:R)=_
      rw [ih.1,c]
    change ((run n w z b k).slope:R)*(step n w z b k).offset+
      (run n w z b k).offset=_
    dsimp only
    rw [map_add,map_smul,smul_eq_mul,unit_eval _ (inside n k),ih.1,ih.2,d,mul_assoc]

end
end HardPetal.AffineTest
