import HardPetal.Lanes.Arithmetic

/-! The parametric move circuits are proved correct for each active
row. No table size or numeral from S1 occurs in those lemmas. -/
namespace HardPetal.Lanes
variable {u i : Nat}
open FigureEight

def swivel (p : Matrix) : Dig → Nat → Matrix
  | [], _ => p
  | x::l,j => swivel (mux x (cut j p) p) l (j+j)

theorem row_swivel (p : Matrix) (l : Dig) (j : Nat) :
    row i (swivel p l j) = rotPos (j * num i l) (row i p) := by
  induction l generalizing p j with
  | nil => simp [swivel,num,rotPos_zero]
  | cons x l ih =>
    rw [swivel,ih,mux_row _ (cut_len j p),row_cut,num,bit]
    cases x.testBit i
    · simp only [Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.zero_add]
      rw [Nat.add_mul,← Nat.mul_assoc,Nat.mul_two,Nat.add_mul]
    · simp only [↓reduceIte,Bool.toNat_true,rotPos_add]
      congr 1
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_two,Nat.add_comm ((j+j)*num i l)]

def unit (u : Nat) : Matrix → Nat
  | a::b::_ => eqN u (plusBit u a) b ||| eqN u (plusBit u b) a
  | _ => 0

def drop2 (u : Nat) : Matrix → Matrix
  | a::b::t => t.map (lower u (pick (less a b) a b))
  | _ => []

theorem delete_spec (h : on u i) (p : Matrix) (q : Word) :
    TMinusAtHead (row i p) q ↔ on (unit u p) i ∧ row i (drop2 u p) = q := by
  rcases p with _|⟨a,_|⟨b,t⟩⟩
  · simp [TMinusAtHead,row,unit]
  · simp [TMinusAtHead,row,unit]
  simp only [TMinusAtHead,row,List.map_cons,List.cons.injEq,unit,on_or,on_eqN h,num_plus,
    bit_true h,drop2,List.map_map,Function.comp_def,num_lower h,if_pick (on_less _ _)]
  have e : (if num i a < num i b then num i a else num i b) = min (num i a) (num i b) := by
    split <;> omega
  rw [e]
  constructor
  · rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,g,rfl⟩
    exact ⟨g,by simp only [List.map_map,Function.comp_def]⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,_,_,⟨rfl,rfl,rfl⟩,g,by simp only [List.map_map,Function.comp_def]⟩

def pair (u : Nat) (m : Dig) (rev : Nat) : Matrix :=
  [pick rev (plusBit u m) m, pick rev m (plusBit u m)]

def place (u : Nat) (p : Matrix) (j m : Dig) (rev : Nat) : Nat → Matrix
  | 0 => pair u m rev ++ p
  | k+1 => mux (eqN u j (digit u (k+1)))
      (p.take (k+1) ++ pair u m rev ++ p.drop (k+1)) (place u p j m rev k)

theorem place_len (u : Nat) (p : Matrix) (j m : Dig) (rev k : Nat) :
    (place u p j m rev k).length=p.length+2 := by
  induction k with
  | zero => simp [place,pair]
  | succ k ih =>
    rw [place,mux,List.length_zipWith,ih]
    simp only [List.length_append,List.length_take,List.length_drop,pair,List.length_cons,
      List.length_nil]
    omega

theorem place_spec (h : on u i) (p : Matrix) (j m : Dig) (rev k : Nat)
    (le : num i j≤k) :
    row i (place u p j m rev k) =
      (row i p).take (num i j) ++ row i (pair u m rev) ++ (row i p).drop (num i j) := by
  induction k with
  | zero => simp [place,show num i j=0 by omega,row]
  | succ k ih =>
    rw [place,mux_row _ (by
      rw [place_len]
      simp only [List.length_append,List.length_take,List.length_drop,pair,List.length_cons,
        List.length_nil]
      omega)]
    have e : on (eqN u j (digit u (k+1))) i ↔ num i j=k+1 := by rw [on_eqN h,num_digit h]
    split
    · next hx => simp [e.mp hx,row,List.map_take,List.map_drop]
    · next hx => exact ih (by have ne := mt e.mpr hx; omega)

def grow (u : Nat) (p : Matrix) (j m : Dig) (rev : Nat) :=
  place u (p.map (raise u m)) j m rev p.length

theorem grow_spec (h : on u i) (p : Matrix) (j m : Dig) (rev : Nat)
    (le : num i j≤p.length) :
    row i (grow u p j m rev) = tPlusAt (row i p) (num i j) (num i m) (rev.testBit i) := by
  rw [grow,place_spec h _ _ _ _ _ le]
  unfold tPlusAt
  have e : row i (pair u m rev) =
      if rev.testBit i then [num i m+1,num i m] else [num i m,num i m+1] := by
    simp only [row,pair,List.map_cons,List.map_nil]
    split
    · next t => rw [pick_yes t,pick_yes t,num_plus,bit_true h]
    · next t => rw [pick_no t,pick_no t,num_plus,bit_true h]
  rw [e]
  simp only [row,List.map_map,Function.comp_def,num_raise h]

def sameness (u : Nat) (a b m w : Dig) :=
  (eqN u a m &&& eqN u b w) ||| (eqN u a w &&& eqN u b m)

theorem sameness_spec (h : on u i) (a b m w : Dig) :
    on (sameness u a b m w) i ↔ samePair (num i a) (num i b) (num i m) (num i w) = true := by
  simp only [sameness,on_or,on_and,on_eqN h,samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]

def inside (u : Nat) (m w a : Dig) := less (plusBit u m) a &&& less a w

theorem inside_spec (h : on u i) (m w a : Dig) :
    on (inside u m w a) i ↔ (num i m+2≤num i a ∧ num i a≤num i w-1) := by
  rw [inside,on_and,on_less,on_less,num_plus,bit_true h]
  omega

def adjacent : Matrix → List (Dig × Dig)
  | a::b::t => (a,b) :: adjacent t
  | _ => []

def paired : Matrix → List (Dig × Dig)
  | [] => []
  | _::t => adjacent t

def readPair (i : Nat) (x : Dig × Dig) := (num i x.1,num i x.2)

theorem row_pairs (p : Matrix) :
    (paired p).map (readPair i) = pairsAtZero (row i p) := by
  have aux (t : Matrix) : (adjacent t).map (readPair i) = pairsAdj (row i t) := by
    induction t using adjacent.induct with
    | case1 a b t ih =>
      rw [adjacent,List.map_cons,ih]
      rfl
    | case2 t ht => rcases t with _|⟨a,_|⟨b,l⟩⟩ <;> first | rfl | exact (ht _ _ _ rfl).elim
  cases p with
  | nil => rfl
  | cons _ t => exact aux t

def someMask {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | s::t => f s ||| someMask f t

def allMask {α : Type} (u : Nat) (f : α → Nat) : List α → Nat
  | [] => u
  | s::t => f s &&& allMask u f t

theorem on_some {α : Type} (f : α → Nat) (l : List α) :
    on (someMask f l) i ↔ ∃ a ∈ l, on (f a) i := by
  induction l with
  | nil => simp [someMask]
  | cons a t ih => rw [someMask,on_or,ih]; simp

theorem on_all (h : on u i) {α : Type} (f : α → Nat) (l : List α) :
    on (allMask u f l) i ↔ ∀ a ∈ l, on (f a) i := by
  induction l with
  | nil => exact iff_of_true h (by simp)
  | cons a t ih => rw [allMask,on_and,ih,List.forall_mem_cons]

def legal (u : Nat) (p : Matrix) (m w : Dig) :=
  let ps := paired p
  let first := someMask (fun t => sameness u t.1 t.2 m (plusBit u w)) ps
  let second := someMask (fun t => sameness u t.1 t.2 (plusBit u m) w) ps
  let other := allMask u (fun t => u ^^^ (inside u m w t.1 ^^^ inside u m w t.2)) ps
  (u ^^^ less w (plusBit u (plusBit u m))) &&& less (plusBit u w) (digit u p.length) &&&
    first &&& second &&& other

theorem interference (h : on u i) (a b m w : Dig) :
    on (u ^^^ (inside u m w a ^^^ inside u m w b)) i ↔
    validOtherPair (num i m) (num i w) (num i a) (num i b) = true := by
  rw [on_xor,iff_true_intro h,on_xor,inside_spec h,inside_spec h]
  simp only [validOtherPair,samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_decide,decide_eq_true_eq]
  simp only [true_iff,Decidable.not_not]
  exact ⟨Or.inr, fun h => by rcases h with ((⟨a,b⟩|⟨a,b⟩)|(⟨a,b⟩|⟨a,b⟩))|g <;> first | exact g | omega⟩

theorem legal_spec (h : on u i) (p : Matrix) (m w : Dig) :
    on (legal u p m w) i ↔
    isValidXMW (pairsAtZero (row i p)) (row i p).length (num i m) (num i w) = true := by
  have mem {α β : Type} (f : α → β) (l : List α) (P : β → Prop) :
      (∃ x ∈ l.map f, P x) ↔ ∃ y ∈ l, P (f y) := by
    constructor
    · rintro ⟨x,mx,px⟩
      obtain ⟨y,t,rfl⟩ := List.mem_map.mp mx
      exact ⟨y,t,px⟩
    · rintro ⟨y,t,py⟩; exact ⟨_,List.mem_map.mpr ⟨y,t,rfl⟩,py⟩
  simp only [legal,on_and,on_xor,iff_true_intro h,on_less,num_digit h,num_plus,bit_true h,
    on_some,on_all h,sameness_spec h,isValidXMW, Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,List.all_eq_true,←row_pairs,row_len,mem,List.forall_mem_map,
    readPair]
  have aux (t : Dig × Dig) := interference h t.1 t.2 m w
  simp only [on_xor,iff_true_intro h] at aux
  simp only [aux]
  simp [Nat.not_lt]
end HardPetal.Lanes
