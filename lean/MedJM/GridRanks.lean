import GridBands
namespace HardPetal.Grid
open Chords

variable {N s m x y j : Nat} {b : Bool}

theorem Shape.offset (g : Shape N s m b) (h : 0<j) (k : j<s) :
    let r := q N m b*j%N
    0<r ∧ r<N ∧ (if b then r=N-m*j ∧ d N<r else r=m*j ∧ r<d N) := by
  have l := g.bounds
  have a := Nat.mul_lt_mul_of_pos_left k g.mult
  rw [Nat.mul_comm m s] at a
  have z := Nat.mul_pos g.mult h
  have e := g.eqn
  cases b
  · simp only [q,Bool.false_eq_true,↓reduceIte] at e ⊢
    rw [Nat.mod_eq_of_lt (show m*j<N by omega)]
    omega
  · simp only [q,ite_true] at e ⊢
    have c : (N-m)*j = N-m*j + N*(j-1) := by
      have small := Nat.le_mul_of_pos_right N h
      rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_one]
      omega
    rw [c,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : N-m*j<N)]
    omega

def finish (p : Word) (x : Nat) := row p (dest p x)
def desc (p : Word) (x : Nat) := decide (finish p x<row p x)
def rank (p : Word) (x z : Nat) := (lanes p x).countP fun y => decide (y<z)

theorem Shape.offsets (g : Shape N s m b) (hx : x<N) (hy : y∈lanes (stride N s) x) :
    ∃ r, 0<r ∧ r<N ∧ (if b then d N<r else r<d N) ∧
      y=(row (stride N s) x+r)%N := by
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp hy
  obtain ⟨j,h,k,rfl⟩ := mem_off.mp ((g.band hx).mem_iff.mp mw)
  obtain ⟨u,v,w⟩ := g.offset h k
  refine ⟨_,u,v,by cases b <;> exact w.2,?_⟩
  rw [g.row_eq (Nat.mod_lt _ (by omega)),g.row_eq hx,Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,
    Nat.mul_add,Nat.add_mod]

theorem Shape.ranges (g : Shape N s m b) (hx : x<N)
    {z : Nat} (hz : z∈lanes (stride N s) x) :
    let p := stride N s
    ((z<row p x ∧ finish p x<z) ↔ b=true ∧ desc p x=true) ∧
    ((row p x<z ∧ z<finish p x) ↔ b=false ∧ desc p x=false) ∧
    z≠row p x ∧ z≠finish p x := by
  have k := g.bounds
  obtain ⟨r,u,v,c,e⟩ := g.offsets hx hz
  have h : row (stride N s) x<N := by rw [g.row_eq hx]; exact Nat.mod_lt _ (by omega)
  have t := wrap h (show d N<N by omega)
  have w := wrap h v
  simp only [desc,finish,g.step_row hx,decide_eq_true_eq,decide_eq_false_iff_not]
  cases b <;> simp at c ⊢ <;> omega

theorem Shape.ranks (g : Shape N s m b) (hx : x<N) :
    let p := stride N s
    let a := rank p x (row p x)
    let z := rank p x (finish p x)
    if desc p x=b then (if b then a=s-1 ∧ z=0 else a=0 ∧ z=s-1) else a=z := by
  dsimp only
  split
  · next e =>
    have l := g.lane_count hx
    unfold rank
    rw [←l]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,List.countP_eq_zero,List.countP_eq_length,
        decide_eq_true_eq]
      exact ⟨fun z h => not_lt_of_ge (((g.ranges hx h).2.1.mpr ⟨rfl,e⟩).1.le),
        fun z h => ((g.ranges hx h).2.1.mpr ⟨rfl,e⟩).2⟩
    · simp only [ite_true,List.countP_eq_zero,List.countP_eq_length,decide_eq_true_eq]
      exact ⟨fun z h => ((g.ranges hx h).1.mpr ⟨rfl,e⟩).1,
        fun z h => not_lt_of_ge (((g.ranges hx h).1.mpr ⟨rfl,e⟩).2.le)⟩
  · next e =>
    apply List.countP_congr
    intro z hz
    have t := g.ranges hx hz
    simp only [decide_eq_true_eq]
    grind

end HardPetal.Grid
