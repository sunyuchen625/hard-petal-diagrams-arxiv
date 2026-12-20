import GridRows
namespace HardPetal.Grid
open Chords

def wraps (p : Word) := (List.range p.length).filter fun x => decide (dest p x<x)
def inside (u v z : Nat) : Bool :=
  if u<v then decide (u<z ∧ z<v) else decide (u<z ∨ z<v)

/-- Scan every horizontal of the word. Keep only those whose open
cyclic intervals contain the current column. -/
def active (p : Word) (x : Nat) :=
  (List.range p.length).filter fun y => inside y (dest p y) (dest p x)

def lanes (p : Word) (x : Nat) := (active p x).map (row p)
def off (N x s : Nat) := (List.range' 1 (s-1)).map fun j => (x+j)%N

variable {N s m x y j : Nat} {b : Bool}

theorem wrap (h : x<N) (k : y<N) : ((x+y)%N=x+y ∧ x+y<N) ∨ (x+y)%N+N=x+y := by
  by_cases a : x+y<N
  · exact .inl ⟨Nat.mod_eq_of_lt a,a⟩
  · right
    rw [Nat.mod_eq_sub_mod (by omega : N≤x+y),Nat.mod_eq_of_lt (by omega)]
    omega

theorem Shape.cut (g : Shape N s m b) :
    (wraps (stride N s)).Perm (List.range' (N-s) s) := by
  have k := g.bounds
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range' 1)).mpr ?_
  intro i
  simp only [List.mem_filter,List.mem_range,stride_length,decide_eq_true_eq,
    List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨h,r⟩
    rw [g.end_col h] at r
    have := wrap h (show s<N by omega)
    exact ⟨i-(N-s),by omega⟩
  · rintro ⟨j,h,e⟩
    have hi : i<N := by omega
    rw [g.end_col hi]
    have := wrap hi (show s<N by omega)
    omega

theorem mem_off : y∈off N x s ↔ ∃ j, 0<j ∧ j<s ∧ (x+j)%N=y := by
  simp only [off,List.mem_map,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,⟨t,h,e⟩,k⟩; exact ⟨j,by omega⟩
  · rintro ⟨j,h,h',k⟩; exact ⟨j,⟨j-1,by omega⟩,k⟩

theorem off_nodup (h : x<N) (e : s<N) : (off N x s).Nodup := by
  apply List.Nodup.map_on _ (List.nodup_range' 1)
  intro i hi j hj eq
  simp only [List.mem_range',Nat.one_mul] at hi hj
  have l := wrap h (show i<N by omega)
  have r := wrap h (show j<N by omega)
  omega

theorem Shape.band (g : Shape N s m b) (hx : x<N) :
    (active (stride N s) x).Perm (off N x s) := by
  have k := g.bounds
  have e : s<N := by omega
  have ax := wrap hx e
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (off_nodup hx e)).mpr ?_
  intro y
  rw [List.mem_filter,List.mem_range,stride_length,mem_off]
  constructor
  · rintro ⟨hy,hit⟩
    have ay := wrap hy e
    rw [g.end_col hx,g.end_col hy] at hit
    unfold inside at hit
    by_cases h : x≤y
    · refine ⟨y-x,?_⟩
      have w := wrap hx (show y-x<N by omega)
      split at hit <;> simp only [decide_eq_true_eq] at hit <;> omega
    · refine ⟨y+N-x,?_⟩
      have w := wrap hx (show y+N-x<N by omega)
      split at hit <;> simp only [decide_eq_true_eq] at hit <;> omega
  · rintro ⟨j,hj,h,rfl⟩
    have hy := Nat.mod_lt (x+j) (by omega : 0<N)
    have ay := wrap hy e
    have w := wrap hx (show j<N by omega)
    rw [g.end_col hx,g.end_col hy,inside]
    split <;> simp only [decide_eq_true_eq] <;> omega

theorem Shape.lane_count (g : Shape N s m b) (hx : x<N) :
    (lanes (stride N s) x).length=s-1 := by
  rw [lanes,List.length_map,(g.band hx).length_eq,off,List.length_map,List.length_range']

theorem Shape.allRows (g : Shape N s m b) :
    ((List.range N).map (row (stride N s))).Perm (List.range N) := by
  have all : (List.range N).map (row (stride N s)) = stride N (q N m b) :=
    List.map_congr_left fun _ h => g.row_eq (List.mem_range.mp h)
  rw [all]
  have hp := stride_petal g.bounds.2.2.2.2.2.2.2 g.coprime.2
  apply (List.perm_ext_iff_of_nodup hp.nodup List.nodup_range).mpr
  intro i
  rw [List.mem_range]
  constructor
  · rintro hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.mod_lt _ (by have := g.bounds; omega)
  · intro hi
    exact List.count_pos_iff.mp (by rw [hp.2.2 _ (by simpa)]; decide)

end HardPetal.Grid
