import HardPetal.Lanes.Digits
import HardPetal.FigureEight

namespace HardPetal.Lanes
open FigureEight
variable {u i : Nat} {x y : Dig} {p q : Matrix}

@[simp] theorem row_len (s : Matrix) : (row i s).length = s.length := List.length_map _

def eqN (u : Nat) (s t : Dig) := u ^^^ diff s t

@[simp] theorem on_eqN (h : on u i) (s t : Dig) : on (eqN u s t) i ↔ num i s = num i t := by
  rw [eqN,on_xor,on_diff,iff_true_intro h]; simp

def diffRow (u : Nat) : Matrix → Matrix → Nat
 | [], [] => 0
 | a::s,b::t => diff a b ||| diffRow u s t
 | _,_ => u

theorem on_diffRow (h : on u i) (s t : Matrix) :
    on (diffRow u s t) i ↔ row i s ≠ row i t := by
  induction s generalizing t with
  | nil =>
    cases t
    · simp [diffRow]
    · exact iff_of_true h (by simp [row])
  | cons a s ih =>
    cases t
    · exact iff_of_true h (by simp [row])
    · rw [diffRow,on_or,on_diff,ih]
      simp only [row,List.map_cons]
      grind

def eqRow (u : Nat) (s t : Matrix) := u ^^^ diffRow u s t

@[simp] theorem on_eqRow (h : on u i) (s t : Matrix) :
    on (eqRow u s t) i ↔ row i s = row i t := by
  rw [eqRow,on_xor,on_diffRow h,iff_true_intro h]; simp

def mux (mask : Nat) (p q : Matrix) : Matrix := List.zipWith (pick mask) p q

theorem mux_len (m : Nat) (e : p.length=q.length) :
    (mux m p q).length=p.length := by simp [mux,e]

theorem mux_row (m : Nat) (e : p.length=q.length) :
    row i (mux m p q) = if m.testBit i then row i p else row i q := by
  induction p generalizing q with
  | nil => obtain rfl := List.length_eq_zero_iff.mp e.symm; simp [mux,row]
  | cons a p ih =>
    cases q with
    | nil => simp at e
    | cons b q =>
      change num i (pick m a b) :: row i (mux m p q) =
        if m.testBit i then num i a :: row i p else num i b :: row i q
      rw [ih (Nat.succ.inj e)]
      split
      · next h => rw [pick_yes h]
      · next h => rw [pick_no h]

def cut (j : Nat) (p : Matrix) :=
  if p.length = 0 then [] else p.drop (j%p.length) ++ p.take (j%p.length)

@[simp] theorem row_cut (j : Nat) (p : Matrix) : row i (cut j p) = rotPos j (row i p) := by
  unfold cut rotPos
  rw [row_len]; split
  · rfl
  · simp [row, List.map_take,List.map_drop]

@[simp] theorem cut_len (j : Nat) (p : Matrix) : (cut j p).length = p.length := by
  rw [← row_len (i:=0),row_cut,rotPos_length,row_len]

def scan (u : Nat) (p : Matrix) : Matrix → Nat → Matrix
  | [], j => cut j p
  | a::t, j => mux (eqN u a []) (cut j p) (scan u p t (j+1))

@[simp] theorem scan_len (u : Nat) (p t : Matrix) (j : Nat) : (scan u p t j).length=p.length := by
  induction t generalizing j with
  | nil => simp [scan]
  | cons a t ih => rw [scan,mux_len _ (by rw [cut_len,ih]),cut_len]

theorem row_scan (h : on u i) (p t : Matrix) (j : Nat) :
    row i (scan u p t j) = rotPos (j+(row i t).idxOf 0) (row i p) := by
  induction t generalizing j with
  | nil => rw [scan,row_cut]; simp [row]
  | cons a t ih =>
    rw [scan,mux_row _ (by rw [cut_len,scan_len]),row_cut,ih]
    change (if on (eqN u a []) i then _ else _) =
      rotPos (j+(num i a :: row i t).idxOf 0) _
    simp only [on_eqN h,num]
    by_cases ha : num i a = 0
    · simp [ha]
    · have eq : (num i a::row i t).idxOf 0 = (row i t).idxOf 0 + 1 := by
        simp [List.idxOf,List.findIdx_cons,ha]
      rw [ite_eq_right ha,eq,show j+1+(row i t).idxOf 0 = j+((row i t).idxOf 0+1) by omega]

def norm (u : Nat) (p : Matrix) := scan u p p 0
@[simp] theorem row_norm (h : on u i) (p : Matrix) :
    row i (norm u p) = fromZero (row i p) := by
  rw [norm,row_scan h,Nat.zero_add,fromZero]

/-- Order the *actual* decoded words. No injectivity of the binary
representation is needed. -/
def earlier : Word → Word → Prop
  | a::p,b::q => a<b ∨ a=b ∧ earlier p q
  | _,_ => False

theorem earlier_irrefl (p : Word) : ¬ earlier p p := by
  induction p <;> simp_all [earlier]

theorem earlier_trans {a b c : Word} (h : earlier a b) (k : earlier b c) : earlier a c := by
  induction a generalizing b c with
  | nil => cases b <;> simp [earlier] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [earlier] at h
    | cons y ys =>
      cases c with
      | nil => simp [earlier] at k
      | cons z zs =>
        rw [earlier] at h k ⊢
        rcases h with h | ⟨rfl,h⟩ <;> rcases k with k | ⟨rfl,k⟩
        · exact .inl (Nat.lt_trans h k)
        · exact .inl h
        · exact .inl k
        · exact .inr ⟨rfl,ih h k⟩

def before (u : Nat) : Matrix → Matrix → Nat
  | a::s,b::t => less a b ||| (eqN u a b &&& before u s t)
  | _,_ => 0

theorem on_before (h : on u i) (p q : Matrix) :
    on (before u p q) i ↔ earlier (row i p) (row i q) := by
  induction p generalizing q with
  | nil => cases q <;> simp [before,row,earlier]
  | cons a p ih =>
    cases q with
    | nil => simp [before,row,earlier]
    | cons b q =>
      rw [before,on_or,on_less,on_and,on_eqN h,ih]
      rfl

structure Table where
  size : Nat
  data : Matrix
  rank : Dig

def Table.words (t : Table) : List Word := (List.range t.size).map fun i => row i t.data
@[simp] theorem Table.mem {t : Table} {w : Word} :
    w ∈ t.words ↔ ∃ i, i<t.size ∧ row i t.data=w := by simp [Table.words]
@[simp] theorem Table.length (t : Table) : t.words.length=t.size := by simp [Table.words]

def Table.sorted (t : Table) : Bool :=
  subset (span (t.size-1)) (before (span t.size) t.data (move [.right 1 (span t.size)] t.data))

theorem Table.nodup {t : Table} (h : t.sorted = true) : t.words.Nodup := by
  have step {j : Nat} (hj : j+1<t.size) : earlier (row j t.data) (row (j+1) t.data) := by
    have b : on (span t.size) j := on_span.mpr (by omega)
    have r := (on_before b _ _).mp (subset_spec h (i:=j) (on_span.mpr (by omega)))
    have e (x : Nat) : (route [.right 1 (span t.size)] x).testBit j = x.testBit (j+1) := by
      change (select (span t.size) (x >>> 1) x).testBit j = _
      rw [selected b,Nat.testBit_shiftRight,Nat.add_comm]
    rwa [row_move e] at r
  have chain {i j : Nat} (lo : i<j) (hi : j<t.size) : earlier (row i t.data) (row j t.data) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lo) with eq | up
      · subst i; exact step hi
      · exact earlier_trans (ih up (by omega)) (step hi)
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb e
  rw [Table.length] at ha hb
  have c := chain (i:=a) e hb
  simp only [Table.words,List.getElem_map,List.getElem_range]
  intro eq
  exact earlier_irrefl _ (eq ▸ c)

end HardPetal.Lanes
