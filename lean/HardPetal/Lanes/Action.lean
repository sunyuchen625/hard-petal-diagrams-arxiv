import HardPetal.Lanes.Moves
import HardPetal.FigureEight
import HardPetal.Lanes.Read

namespace HardPetal.Lanes
open FigureEight

variable {u i : Nat} in
@[simp] theorem row_norm (h : on u i) (p : Matrix) :
    row i (norm u p) = fromZero (row i p) := by
  rw [norm,row_scan h,Nat.zero_add]
  rfl


inductive Op | rotate | reflect | erase | exchange | insert

def rest : Word → Word
  | x::y::t => t.map (fun z => if z < min x y then z else z-2)
  | _ => []

def raw (p : Word) (a b c : Nat) (rev : Bool) : Op → Word
  | .rotate => rotHeight p
  | .reflect => symWord p
  | .erase => rest (rotPos a p)
  | .exchange => (rotPos c p).map (swapMW a b)
  | .insert => tPlusAt p a b rev

def can (p : Word) (a b c : Nat) : Op → Prop
  | .rotate | .reflect => True
  | .erase => a < p.length ∧ TMinusAtHead (rotPos a p) (rest (rotPos a p))
  | .exchange => c < p.length ∧ p.length%2 = 1 ∧ 5≤p.length ∧
      isValidXMW (pairsAtZero (rotPos c p)) p.length a b = true
  | .insert => a < p.length ∧ b ≤ p.length

def Follows (p q : Word) : Prop :=
  q = fromZero (rotHeight p) ∨ q = fromZero (symWord p) ∨
    ∃ j, j<p.length ∧ ∃ v, (TMinusAtHead (rotPos j p) v ∨ XMoveAtZero (rotPos j p) v) ∧ q = fromZero v

def Inserted (p q : Word) : Prop :=
  ∃ j m r, j<p.length ∧ m≤p.length ∧ q=fromZero (tPlusAt p j m r)

theorem erased {p q : Word} (h : TMinusAtHead p q) : rest p=q := by
  obtain ⟨x,y,t,rfl,_,rfl⟩ := h
  rfl

theorem exchange_effect (p : Word) (j a b : Nat) (h : can p a b j .exchange) :
    XMoveAtZero (rotPos j p) ((rotPos j p).map (swapMW a b)) := by
  obtain ⟨_,o,k,tests⟩ := h
  simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true] at tests
  rw [XMoveAtZero,rotPos_length]
  exact ⟨o,k,a,b,tests.1.1.1.1,tests.1.1.1.2,tests.1.1.2,tests.1.2,tests.2,rfl⟩

theorem raw_legal {p : Word} {a b c : Nat} {op : Op} (rev : Bool) (h : can p a b c op) :
    match op with
    | .insert => Inserted p (fromZero (raw p a b c rev op))
    | _ => Follows p (fromZero (raw p a b c rev op)) := by
  cases op with
  | rotate => exact .inl rfl
  | reflect => exact .inr (.inl rfl)
  | erase => exact .inr (.inr ⟨a,h.1,_,.inl h.2,rfl⟩)
  | exchange => exact .inr (.inr ⟨c,h.1,_,.inr (exchange_effect p c a b h),rfl⟩)
  | insert => exact ⟨a,b,rev,h.1,h.2,rfl⟩

def after (u : Nat) (p : Matrix) (h : Hint) : Op → Matrix
  | .rotate => turn u p
  | .reflect => flip u p
  | .erase => drop2 u (swivel p h.a 1)
  | .exchange => cross u (swivel p h.c 1) h.a h.b
  | .insert => grow u p h.a h.b (h.c.headD 0)

def permits (u : Nat) (p : Matrix) (h : Hint) : Op → Nat
  | .rotate | .reflect => u
  | .erase => less h.a (digit u p.length) &&& unit u (swivel p h.a 1)
  | .exchange => if p.length%2=1 && 5≤p.length then
        less h.c (digit u p.length) &&& legal u (swivel p h.c 1) h.a h.b else 0
  | .insert => less h.a (digit u p.length) &&& (u ^^^ less (digit u p.length) h.b)

variable {u i : Nat}

theorem num0 (d : Dig) : (d.headD 0).testBit i = decide (num i d % 2 = 1) := by
  rw [split_num]
  unfold bit
  cases (d.headD 0).testBit i <;> simp <;> omega

theorem row_drop (hu : on u i) (p : Matrix) : row i (drop2 u p)=rest (row i p) := by
  rcases p with _|⟨a,_|⟨b,t⟩⟩
  · rfl
  · rfl
  simp only [row,drop2,List.map_cons,rest,List.map_map,Function.comp_def,num_lower hu,
    if_pick (on_less _ _)]
  rw [show (if num i a < num i b then num i a else num i b)=min (num i a) (num i b) by
    split <;> omega]

theorem on_unit (hu : on u i) (p : Matrix) :
    on (unit u p) i ↔ TMinusAtHead (row i p) (rest (row i p)) := by
  rw [delete_spec hu,row_drop hu,eq_self,and_true]

theorem permits_spec (hu : on u i) (p : Matrix) (h : Hint) (op : Op) :
    on (permits u p h op) i ↔ can (row i p) (num i h.a) (num i h.b) (num i h.c) op := by
  cases op with
  | rotate | reflect => exact iff_true_intro hu
  | erase =>
    rw [permits,can,on_and,on_less,num_digit hu,on_unit hu,row_swivel,Nat.one_mul,row_len]
  | exchange =>
    simp only [permits,can,Bool.and_eq_true,decide_eq_true_eq,row_len]
    split
    · next e =>
      rw [on_and,on_less,num_digit hu,legal_spec hu,row_swivel,Nat.one_mul,rotPos_length,row_len]
      simp [e.1,e.2]
    · next e => simp only [on_zero]; grind
  | insert =>
    rw [permits,can,on_and,on_less,num_digit hu,on_xor,on_less,num_digit hu,row_len,
      iff_true_intro hu,true_iff,Nat.not_lt]

theorem after_spec (hu : on u i) (p : Matrix) (h : Hint) (op : Op)
    (good : ∀ a ∈ row i p, a < (row i p).length)
    (yes : can (row i p) (num i h.a) (num i h.b) (num i h.c) op) :
    row i (after u p h op) =
      raw (row i p) (num i h.a) (num i h.b) (num i h.c) ((h.c.headD 0).testBit i) op := by
  rw [row_len] at good
  cases op with
  | rotate => exact turn_spec hu _ good
  | reflect => exact flip_spec hu _
  | erase => rw [after,row_drop hu,row_swivel,Nat.one_mul]; rfl
  | exchange => rw [after,cross_spec hu,row_swivel,Nat.one_mul]; rfl
  | insert =>
    have l := yes.1
    rw [row_len] at l
    exact grow_spec hu _ _ _ _ (Nat.le_of_lt l)

end HardPetal.Lanes
