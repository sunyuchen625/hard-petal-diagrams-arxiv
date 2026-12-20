import HardPetal.Lanes.Parents

namespace HardPetal.Lanes
open FigureEight
/-! For an input table of m rows, stack one m-row block per
(j, height, orientation). Each one of those positions must route to a
matching row of the next table. No insertion list is taken on trust. -/
abbrev Tag := Nat × Nat × Bool

def tags (n : Nat) : List Tag := (List.range n).flatMap fun j =>
  (List.range (n+1)).flatMap fun h => [(j,h,false),(j,h,true)]

theorem mem_tags {j h n : Nat} (r : Bool) (hj : j<n) (hh : h≤n) :
    (j,h,r) ∈ tags n := by
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_flatMap.mpr
    ⟨h,List.mem_range.mpr (by omega),?_⟩⟩
  cases r <;> simp

def stack (m : Nat) (f : Tag → Nat) : List Tag → Nat
  | [] => 0
  | x::t => select (span m) (f x) (stack m f t <<< m)

def numbers (m : Nat) (f : Tag → Nat) : List Tag → Dig
  | [] => []
  | x::t => pick (span m) (digit (span m) (f x)) ((numbers m f t).map (· <<< m))

variable {i k m : Nat}

theorem stack_test (hi : i<m) (f : Tag → Nat) (t : List Tag) (hk : k<t.length) :
    (stack m f t).testBit (k*m+i) = (f t[k]).testBit i := by
  induction t generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,stack,selected (on_span.mpr hi)]
      rfl
    | succ k =>
      have big : m≤k.succ*m+i := by rw [Nat.succ_mul]; omega
      rw [stack,skipped (mt on_span.mp (Nat.not_lt.mpr big)),Nat.testBit_shiftLeft,
        decide_eq_true big,Bool.true_and,show k.succ*m+i-m=k*m+i by rw [Nat.succ_mul]; omega,
        List.getElem_cons_succ,ih (k:=k) (by simpa using hk)]

theorem num_lift (big : m≤i) (d : Dig) : num i (d.map (· <<< m)) = num (i-m) d := by
  induction d with
  | nil => rfl
  | cons a d ih => rw [List.map_cons,num,num,ih,bit,bit,Nat.testBit_shiftLeft,decide_eq_true big,Bool.true_and]

theorem numbers_test (hi : i<m) (f : Tag → Nat) (t : List Tag) (hk : k<t.length) :
    num (k*m+i) (numbers m f t) = f t[k] := by
  induction t generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,numbers,pick_yes (on_span.mpr hi),num_digit (on_span.mpr hi)]
      rfl
    | succ k =>
      have big : m≤k.succ*m+i := by rw [Nat.succ_mul]; omega
      rw [numbers,pick_no (mt on_span.mp (Nat.not_lt.mpr big)),num_lift big,
        show k.succ*m+i-m=k*m+i by rw [Nat.succ_mul]; omega,
        List.getElem_cons_succ,ih (k:=k) (by simpa using hk)]

def box (m : Nat) (t : List Tag) (p : Matrix) :=
  p.map (List.map (fun a => stack m (fun _ => a) t))

theorem row_box (hi : i<m) (t : List Tag) (hk : k<t.length) (p : Matrix) :
    row (k*m+i) (box m t p) = row i p := by
  have read (d : Dig) :
      num (k*m+i) (d.map (fun a => stack m (fun _ => a) t)) = num i d := by
    induction d with
    | nil => rfl
    | cons a d ih => rw [List.map_cons,num,num,ih,bit,bit,stack_test hi _ _ hk]
  simp [row,box,Function.comp_def,read]

def spread (m : Nat) (t : List Tag) (p : Matrix) :=
  grow (span (t.length*m)) (box m t p)
    (numbers m Prod.fst t) (numbers m (·.2.1) t)
    (stack m (fun x => if x.2.2 then span m else 0) t)

theorem block_index (hi : i<m) {n : Nat} (hk : k<n) : k*m+i < n*m := by
  have l := Nat.mul_le_mul_right m hk
  rw [Nat.succ_mul] at l
  omega

theorem spread_spec (hi : i<m) (t : List Tag) (hk : k<t.length) (p : Matrix)
    {j h : Nat} {r : Bool} (he : t[k]=(j,h,r)) (hj : j<p.length) :
    row (k*m+i) (spread m t p) = tPlusAt (row i p) j h r := by
  have hu := on_span.mpr (block_index hi hk)
  have le : num (k*m+i) (numbers m Prod.fst t)≤(box m t p).length := by
    rw [numbers_test hi _ _ hk,he,box,List.length_map]
    exact Nat.le_of_lt hj
  rw [spread,grow_spec hu _ _ _ _ le,row_box hi _ hk,numbers_test hi _ _ hk,
    numbers_test hi _ _ hk,stack_test hi _ _ hk,he]
  cases r <;> simp [on_span.mpr hi]

def insertionTest (s d : Table) (path : Route) : Bool :=
  let t := tags s.data.length
  let u := span (t.length*s.size)
  subset u (route path (span d.size)) &&
    subset u (eqRow u (norm u (spread s.size t s.data)) (move path d.data))

theorem insertion_spec {s d : Table} {path : Route} (ok : insertionTest s d path=true) :
    Grows s d := by
  intro p hp q hq
  obtain ⟨i,hi,rfl⟩ := Table.mem.mp hp
  obtain ⟨j,h,r,hj,hh,rfl⟩ := hq
  rw [row_len] at hj hh
  obtain ⟨k,hk,he⟩ := List.getElem_of_mem (mem_tags r hj hh)
  obtain ⟨look,same⟩ := Bool.and_eq_true_iff.mp ok
  have hu := on_span.mpr (block_index hi hk)
  obtain ⟨l,hl,cv⟩ := copy look hu
  have e := (on_eqRow hu _ _).mp (subset_spec same hu)
  rw [row_move cv,row_norm hu,spread_spec hi _ hk _ he hj] at e
  exact Table.mem.mpr ⟨l,hl,e.symm⟩

end HardPetal.Lanes
