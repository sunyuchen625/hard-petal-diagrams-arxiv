import HardPetal.Lanes.Route

/-! A binary number in every lane, least significant bit first.
Widths are arbitrary. Carries are retained, and comparisons and
multiplexing zero-extend shorter inputs. -/
namespace HardPetal.Lanes
abbrev Dig := List Nat
abbrev Matrix := List Dig

def bit (i x : Nat) : Nat := (x.testBit i).toNat
def num (i : Nat) : Dig → Nat
  | [] => 0
  | x :: l => bit i x + 2 * num i l
def row (i : Nat) (p : Matrix) := p.map (num i)

variable {u i : Nat} {x y : Dig} {p q : Matrix}

@[simp] theorem bit_zero (i : Nat) : bit i 0 = 0 := by simp [bit]
theorem bit_bound (x i : Nat) : bit i x ≤ 1 := by
  unfold bit; cases x.testBit i <;> decide

theorem bit_true (h : on u i) : bit i u = 1 := by simp [bit,h]
theorem bit_false (h : ¬on u i) : bit i u = 0 := by
  have e : u.testBit i = false := Bool.not_eq_true _ |>.mp h
  simp [bit,e]

def pick (m : Nat) : Dig → Dig → Dig
  | [], l => l.map (fun b => select m 0 b)
  | a::s, [] => (a::s).map (fun b => b &&& m)
  | a::s, b::t => select m a b :: pick m s t

theorem pick_yes (h : on u i) (s t : Dig) : num i (pick u s t) = num i s := by
  induction s generalizing t with
  | nil =>
    induction t with
    | nil => rfl
    | cons a t ih =>
      simp only [pick,List.map_cons,num,bit,selected h] at ih ⊢
      rw [ih]; simp
  | cons a s ih =>
    cases t with
    | nil =>
      specialize ih []
      simp only [pick,List.map_cons,num,bit,Nat.testBit_and,show u.testBit i=true from h,
        Bool.and_true] at ih ⊢
      have aux (l : Dig) : num i (l.map (fun b => b &&& u)) = num i l := by
        induction l <;> simp_all only [num,List.map_cons,List.map_nil,bit,Nat.testBit_and,
          show u.testBit i=true from h,Bool.and_true]
      rw [aux]
    | cons b t => simp only [pick,num,ih,bit,selected h]

theorem pick_no (h : ¬on u i) (s t : Dig) : num i (pick u s t) = num i t := by
  induction s generalizing t with
  | nil =>
    induction t with
    | nil => rfl
    | cons a t ih =>
      simp only [pick,List.map_cons,num,bit,skipped h] at ih ⊢
      rw [ih]
  | cons a s ih =>
    cases t with
    | nil =>
      have e : u.testBit i = false := Bool.not_eq_true _ |>.mp h
      have aux (l : Dig) : num i (l.map (fun b => b &&& u)) = 0 := by
        induction l <;> simp_all only [num,List.map_cons,List.map_nil,bit,Nat.testBit_and,
          Bool.and_false,Bool.toNat_false,Nat.zero_add,Nat.mul_zero]
      exact aux _
    | cons b t => simp only [pick,num,ih,bit,skipped h]

def anyBits : Dig → Nat
  | [] => 0
  | b::t => b ||| anyBits t

theorem nonzero (s : Dig) : on (anyBits s) i ↔ num i s ≠ 0 := by
  induction s with
  | nil => simp [num,anyBits]
  | cons b s ih =>
    rw [anyBits,on_or,ih,num]
    unfold bit on
    cases b.testBit i <;> simp <;> omega

def diff : Dig → Dig → Nat
  | [], t => anyBits t
  | a::s, [] => anyBits (a::s)
  | a::s, b::t => (a ^^^ b) ||| diff s t

@[simp] theorem on_diff (s t : Dig) : on (diff s t) i ↔ num i s ≠ num i t := by
  induction s generalizing t with
  | nil => simp only [diff,num,nonzero,ne_comm]
  | cons a s ih =>
    cases t with
    | nil => exact nonzero _
    | cons b t =>
      rw [diff,on_or,on_xor,ih,num,num]
      simp only [on, bit]
      cases a.testBit i <;> cases b.testBit i <;> simp <;> omega

def belowAux : Dig → Dig → Nat → Nat
  | [], t, k => anyBits t ||| k
  | a::s, [], k => k ^^^ (k &&& anyBits (a::s))
  | a::s, b::t, k => belowAux s t (select (a ^^^ b) b k)

theorem belowAux_spec (s t : Dig) (k : Nat) :
    on (belowAux s t k) i ↔ num i s < num i t ∨ (num i s = num i t ∧ on k i) := by
  induction s generalizing t k with
  | nil =>
    rw [belowAux,on_or,nonzero,num]
    unfold on; cases k.testBit i <;> simp <;> omega
  | cons a s ih =>
    cases t with
    | nil =>
      rw [belowAux,on_xor,on_and,nonzero,show num i [] = 0 from rfl]
      unfold on; cases k.testBit i <;> simp <;> omega
    | cons b t =>
      rw [belowAux,ih,num,num]
      have aux : on (select (a ^^^ b) b k) i ↔
          bit i a < bit i b ∨ (bit i a = bit i b ∧ on k i) := by
        simp only [select,on_xor,on_and,on,bit]
        cases a.testBit i <;> cases b.testBit i <;> cases k.testBit i <;> decide
      rw [aux]
      have := bit_bound a i
      have := bit_bound b i
      unfold on; cases k.testBit i <;> simp <;> omega

def less (a b : Dig) := belowAux a b 0

@[simp] theorem on_less (s t : Dig) : on (less s t) i ↔ num i s < num i t := by
  simp [less,belowAux_spec]

def plusBit (c : Nat) : Dig → Dig
  | [] => [c]
  | b::t => (c ^^^ b) :: plusBit (c &&& b) t

@[simp] theorem num_plus (s : Dig) (c : Nat) :
    num i (plusBit c s) = num i s + bit i c := by
  induction s generalizing c with
  | nil => simp [plusBit,num]
  | cons b t ih =>
    have k : bit i (c ^^^ b) + 2*bit i (c &&& b) = bit i b + bit i c := by
      simp only [bit,Nat.testBit_xor,Nat.testBit_and]
      cases c.testBit i <;> cases b.testBit i <;> decide
    rw [plusBit,num,ih,num]; omega

def digit (u : Nat) : Nat → Dig
  | 0 => []
  | n+1 => (if (n+1)%2=1 then u else 0) :: digit u ((n+1)/2)
termination_by n => n

@[simp] theorem num_digit (h : on u i) (k : Nat) : num i (digit u k) = k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => rw [digit,num]
    | succ k =>
      rw [digit,num,ih _ (by omega)]
      split
      · rw [bit_true h]; omega
      · rw [bit_zero]; omega

theorem read_route {r : Route} {j : Nat} (h : ∀ b : Nat, (route r b).testBit i = b.testBit j)
    (s : Dig) : num i (s.map (route r)) = num j s := by
  induction s <;> simp_all only [List.map_cons,List.map_nil,num,bit]

def move (r : Route) (p : Matrix) : Matrix := p.map (List.map (route r))
theorem row_move {r : Route} {j : Nat}
    (h : ∀ b : Nat, (route r b).testBit i = b.testBit j) (s : Matrix) :
    row i (move r s) = row j s := by
  simp [row,move,Function.comp_def,read_route h]

end HardPetal.Lanes
