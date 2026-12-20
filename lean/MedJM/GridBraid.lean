import GridRanks

/-! Read all columns in their actual order. A moving strand is the
overstrand. Generator indices are the one-based lesser lane numbers. -/
namespace HardPetal.Grid
open Chords

abbrev Letter := Nat × Bool
abbrev Braid := List Letter

def sweep (a z : Nat) : Braid :=
  if z<a then ((List.range' (z+1) (a-z)).reverse.map fun i => (i,true))
  else (List.range' (a+1) (z-a)).map fun i => (i,false)

def letters (p : Word) (x : Nat) :=
  sweep (rank p x (row p x)) (rank p x (finish p x))

def scan (p : Word) := (List.range p.length).mergeSort (fun x y => decide (dest p x≤dest p y))
def read (p : Word) := (scan p).flatMap (letters p)

def delta (s : Nat) (b : Bool) : Braid :=
  if b then (List.range' 1 (s-1)).reverse.map fun i => (i,true)
  else (List.range' 1 (s-1)).map fun i => (i,false)

def power (w : Braid) (n : Nat) := (List.replicate n w).flatten

variable {N s m x : Nat} {b : Bool}

theorem Shape.tile (g : Shape N s m b) (hx : x<N) :
    letters (stride N s) x=if desc (stride N s) x=b then delta s b else [] := by
  have r := g.ranks hx
  have k := g.strands
  unfold letters
  dsimp only at r
  split at r
  · next e =>
    simp only [e,ite_true]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at r
      rw [r.1,r.2]; simp [sweep,delta]
    · simp only [ite_true] at r
      rw [r.1,r.2]; simp [sweep,delta,show 0<s-1 by omega]
  · next e => rw [r]; simp [e,sweep]

theorem sweep_count (k l : Nat) (b : Bool) :
    ((List.range (k+l)).countP fun i => decide (k≤i) == b) = if b then l else k := by
  rw [List.range_add,List.countP_append,List.countP_map]
  cases b
  · rw [List.countP_eq_length.mpr (by intro i hi; have := List.mem_range.mp hi; simp; omega),
        List.countP_eq_zero.mpr (by intro i _; simp),List.length_range]
    simp
  · rw [List.countP_eq_zero.mpr (by intro i hi; have := List.mem_range.mp hi; simp; omega),
        List.countP_eq_length.mpr (by intro i _; simp),List.length_range]
    simp

theorem Shape.scan_perm (_g : Shape N s m b) : (scan (stride N s)).Perm (List.range N) := by
  unfold scan
  rw [stride_length]
  exact List.mergeSort_perm _ _

def turns (s m : Nat) (b : Bool) := if b then s*m+1 else s*m-1

theorem Shape.count (g : Shape N s m b) :
    ((scan (stride N s)).countP (fun x => desc (stride N s) x == b)) = turns s m b := by
  have l := g.bounds
  have eq : ∀ i<N, desc (stride N s) i=decide (N-d N≤row (stride N s) i) := by
    intro i hi
    have k : row (stride N s) i<N := by rw [g.row_eq hi];exact Nat.mod_lt _ (by omega)
    have u := wrap k (show d N<N by omega)
    rw [desc,finish,g.step_row hi,decide_eq_decide]
    omega
  let f := fun i => decide (N-d N≤i) == b
  have z : (List.range N).countP f = turns s m b := by
    have t := sweep_count (N-d N) (d N) b
    rw [Nat.sub_add_cancel (by omega : d N≤N)] at t
    have e := g.eqn
    rw [show (List.range N).countP f = _ from t,turns]
    split <;> split at e <;> first | contradiction | omega
  rw [g.scan_perm.countP_eq,←z,←g.allRows.countP_eq f,List.countP_map]
  exact List.countP_congr (by intro x h; simp only [Function.comp_def,f,eq x (List.mem_range.mp h)])

theorem collect (l : List Nat) (f : Nat → Bool) (w : Braid) :
    (l.flatMap fun i => if f i then w else []) = power w (l.countP f) := by
  induction l with
  | nil => simp [power]
  | cons i l ih =>
    rw [List.flatMap_cons,List.countP_cons,ih]
    cases h : f i <;> simp [power,List.replicate_succ]

theorem Shape.reading (g : Shape N s m b) :
    read (stride N s)=power (delta s b) (turns s m b) := by
  rw [read,←g.count,←collect]
  apply List.flatMap_congr
  intro x hx
  rw [g.tile (List.mem_range.mp (g.scan_perm.mem_iff.mp hx))]
  simp

end HardPetal.Grid
#print axioms HardPetal.Grid.Shape.reading
