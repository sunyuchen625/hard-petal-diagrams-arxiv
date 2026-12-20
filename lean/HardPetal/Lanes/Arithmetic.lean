import HardPetal.Lanes.Rows
namespace HardPetal.Lanes
variable {u i : Nat}

/-- Subtraction with a one-bit borrow. Carry out of the most
significant end signals underflow. -/
def borrow (x y c : Nat) := select (x ^^^ y) y c

theorem borrow_spec (x y c : Nat) :
    bit i x + 2*bit i (borrow x y c) = bit i (x ^^^ y ^^^ c) + bit i y + bit i c := by
  simp only [bit,borrow,select,Nat.testBit_and,Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> decide

def subAux : Dig → Dig → Nat → Nat × Dig
  | [],t,c => (anyBits t ||| c,[])
  | a::s,t,c =>
    let b := t.headD 0
    let z := subAux s t.tail (borrow a b c)
    (z.1,(a ^^^ b ^^^ c) :: z.2)

theorem split_num (t : Dig) : num i t = bit i (t.headD 0) + 2*num i t.tail := by
  cases t <;> simp [num]

theorem subAux_spec (s t : Dig) (c : Nat) :
    (on (subAux s t c).1 i ↔ num i s < num i t + bit i c) ∧
    (¬on (subAux s t c).1 i → num i (subAux s t c).2 + num i t + bit i c = num i s) := by
  induction s generalizing t c with
  | nil =>
    simp only [subAux,on_or,nonzero,num]
    unfold bit on
    cases c.testBit i <;> simp <;> omega
  | cons a s ih =>
    obtain ⟨b,d⟩ := ih t.tail (borrow a (t.headD 0) c)
    have hv := borrow_spec (i:=i) a (t.headD 0) c
    have hx := bit_bound (a ^^^ t.headD 0 ^^^ c) i
    have ht := split_num (i:=i) t
    simp only [subAux,num]
    exact ⟨by rw [b]; omega,fun h => by specialize d h; omega⟩

def minus (s t : Dig) : Dig :=
  let z := subAux s t 0
  pick z.1 [] z.2

@[simp] theorem num_minus (s t : Dig) : num i (minus s t) = num i s - num i t := by
  obtain ⟨a,b⟩ := subAux_spec (i:=i) s t 0
  rw [bit_zero,Nat.add_zero] at a b
  by_cases e : on (subAux s t 0).1 i
  · rw [minus,pick_yes e,num,Nat.sub_eq_zero_of_le (Nat.le_of_lt (a.mp e))]
  · specialize b e
    rw [minus,pick_no e]; omega

theorem if_pick {m : Nat} {P : Prop} [Decidable P] (e : on m i ↔ P) (s t : Dig) :
    num i (pick m s t) = if P then num i s else num i t := by
  split
  · next h => exact pick_yes (e.mpr h) _ _
  · next h => exact pick_no (fun g => h (e.mp g)) _ _

def raise (u : Nat) (m a : Dig) : Dig := pick (less a m) a (plusBit u (plusBit u a))
def lower (u : Nat) (m a : Dig) : Dig := pick (less a m) a (minus a (digit u 2))
def swap (u : Nat) (m w a : Dig) : Dig :=
  pick (eqN u a m) (plusBit u m) (pick (eqN u a (plusBit u m)) m
    (pick (eqN u a w) (plusBit u w) (pick (eqN u a (plusBit u w)) w a)))

@[simp] theorem num_raise (h : on u i) (m a : Dig) :
    num i (raise u m a) = gShift (num i m) (num i a) := by
  rw [raise,if_pick (on_less _ _),num_plus,num_plus,bit_true h]
  rfl

@[simp] theorem num_lower (h : on u i) (m a : Dig) :
    num i (lower u m a) =
      if num i a < num i m then num i a else num i a - 2 := by
  rw [lower,if_pick (on_less _ _),num_minus,num_digit h]

@[simp] theorem num_swap (h : on u i) (m w a : Dig) :
    num i (swap u m w a) = swapMW (num i m) (num i w) (num i a) := by
  unfold swap
  simp only [if_pick (on_eqN h _ _),num_plus,bit_true h,swapMW]

def verifyLt (u n : Nat) : Matrix → Nat
  | [] => u
  | a::p => less a (digit u n) &&& verifyLt u n p

theorem verifyLt_spec (h : on u i) (p : Matrix) (n : Nat) :
    on (verifyLt u n p) i ↔ ∀ a ∈ row i p, a<n := by
  induction p with
  | nil => exact iff_of_true h (by simp [row])
  | cons a p ih =>
    rw [verifyLt,on_and,on_less,num_digit h,ih]
    simp [row]

def Table.sane (t : Table) : Bool :=
  match t.data with
  | [] => false
  | a::_ => subset (span t.size) (eqN (span t.size) a [] &&&
      verifyLt (span t.size) t.data.length t.data)

theorem Table.sane_spec {t : Table} (h : t.sane = true) (hi : i<t.size) :
    (row i t.data).head? = some 0 ∧ ∀ a ∈ row i t.data, a<t.data.length := by
  have g := on_span.mpr hi
  unfold Table.sane at h
  cases e : t.data with
  | nil => rw [e] at h; contradiction
  | cons a p =>
    rw [e] at h
    obtain ⟨z,v⟩ := on_and.mp (subset_spec h g)
    exact ⟨congrArg some ((on_eqN g _ _).mp z),(verifyLt_spec g _ _).mp v⟩

def turn (u : Nat) (p : Matrix) : Matrix :=
  p.map fun a => pick (eqN u (plusBit u a) (digit u p.length)) [] (plusBit u a)
def flip (u : Nat) (p : Matrix) : Matrix :=
  p.reverse.map (minus (digit u (p.length-1)))
def cross (u : Nat) (p : Matrix) (m w : Dig) : Matrix := p.map (swap u m w)

theorem turn_spec (h : on u i) (p : Matrix) (good : ∀ a ∈ row i p, a<p.length) :
    row i (turn u p) = rotHeight (row i p) := by
  rw [rotHeight,row_len]
  simp only [row,turn,List.map_map]
  apply List.map_congr_left
  intro a ha
  have b := good (num i a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  simp only [Function.comp_apply,if_pick (on_eqN h _ _),num_plus,num_digit h,bit_true h,num]
  split
  · next e => rw [e,Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem flip_spec (h : on u i) (p : Matrix) :
    row i (flip u p) = symWord (row i p) := by
  rw [symWord,row_len]
  simp only [flip,row,List.map_map,List.map_reverse,Function.comp_def,num_minus,num_digit h]

theorem cross_spec (h : on u i) (p : Matrix) (m w : Dig) :
    row i (cross u p m w) = (row i p).map (swapMW (num i m) (num i w)) := by
  simp [row,cross,Function.comp_def,num_swap h]

end HardPetal.Lanes
