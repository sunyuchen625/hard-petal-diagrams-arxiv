import HardPetal.FigureEight
import HardPetal.GammaSuperRigid

namespace HardPetal
namespace InsertionCounts

open FigureEight

/-! ### Fast `O(11)` left-inverse deletion witness (zero sorting, pure kernel `decide`) -/

def fOrbitLit : List Word :=
  [ [0, 2, 6, 1, 7, 4, 8, 3, 5], [0, 4, 6, 1, 3, 7, 2, 8, 5], [0, 6, 1, 5, 7, 2, 4, 8, 3]
  , [0, 4, 1, 7, 2, 6, 8, 3, 5], [0, 4, 6, 1, 5, 2, 8, 3, 7], [0, 4, 8, 1, 5, 7, 2, 6, 3]
  , [0, 2, 6, 8, 3, 7, 4, 1, 5], [0, 4, 8, 5, 2, 6, 1, 3, 7], [0, 6, 3, 7, 2, 4, 8, 1, 5] ]

theorem fOrbitLit_eq : Row.E.members = fOrbitLit := by decide

/-- Find the first cyclic index `i` where `w[i]` and `w[(i+1) % |w|]` differ by 1. -/
def findUnitIdxAux (first : Nat) : Nat → Word → Option Nat
  | _, [] => none
  | i, [a] => if Nat.beq (a + 1) first || Nat.beq (first + 1) a then some i else none
  | i, a :: b :: rest =>
    if Nat.beq (a + 1) b || Nat.beq (b + 1) a then some i
    else findUnitIdxAux first (i + 1) (b :: rest)

def findUnitIdx : Word → Option Nat
  | [] => none
  | w@(a :: _) => findUnitIdxAux a 0 w

/-- Fast zero-normalization for 11-element words. -/
def canon11 : Word → Word
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] =>
    if Nat.beq x0 0 then [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10]
    else if Nat.beq x1 0 then [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x0]
    else if Nat.beq x2 0 then [x2, x3, x4, x5, x6, x7, x8, x9, x10, x0, x1]
    else if Nat.beq x3 0 then [x3, x4, x5, x6, x7, x8, x9, x10, x0, x1, x2]
    else if Nat.beq x4 0 then [x4, x5, x6, x7, x8, x9, x10, x0, x1, x2, x3]
    else if Nat.beq x5 0 then [x5, x6, x7, x8, x9, x10, x0, x1, x2, x3, x4]
    else if Nat.beq x6 0 then [x6, x7, x8, x9, x10, x0, x1, x2, x3, x4, x5]
    else if Nat.beq x7 0 then [x7, x8, x9, x10, x0, x1, x2, x3, x4, x5, x6]
    else if Nat.beq x8 0 then [x8, x9, x10, x0, x1, x2, x3, x4, x5, x6, x7]
    else if Nat.beq x9 0 then [x9, x10, x0, x1, x2, x3, x4, x5, x6, x7, x8]
    else [x10, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]
  | w => fromZero w

private theorem idxOf_zero_of_ne {a : Nat} {xs : List Nat} (h : a ≠ 0) :
    (a :: xs).idxOf 0 = xs.idxOf 0 + 1 := by
  simp [List.idxOf, List.findIdx_cons, h]

private theorem nat_beq_zero_of_ne {a : Nat} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases a with
  | zero => exact (h rfl).elim
  | succ _ => rfl

private theorem canon11_eq_fromZero (w : Word) (hw : w.length = 11) (h0 : 0 ∈ w) :
    canon11 w = fromZero w := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,rfl⟩ := list_eq_11 w hw
  unfold canon11 fromZero
  dsimp only
  by_cases h0' : x0 = 0
  · subst h0'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h0', idxOf_zero_of_ne h0']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1' : x1 = 0
  · subst h1'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h1', idxOf_zero_of_ne h1']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h2' : x2 = 0
  · subst h2'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h2', idxOf_zero_of_ne h2']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h3' : x3 = 0
  · subst h3'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h3', idxOf_zero_of_ne h3']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h4' : x4 = 0
  · subst h4'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h4', idxOf_zero_of_ne h4']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h5' : x5 = 0
  · subst h5'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h5', idxOf_zero_of_ne h5']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h6' : x6 = 0
  · subst h6'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h6', idxOf_zero_of_ne h6']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h7' : x7 = 0
  · subst h7'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h7', idxOf_zero_of_ne h7']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h8' : x8 = 0
  · subst h8'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h8', idxOf_zero_of_ne h8']; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h9' : x9 = 0
  · subst h9'; simp [List.idxOf_cons_self, rotPos]
  rw [nat_beq_zero_of_ne h9', idxOf_zero_of_ne h9']; simp only [Bool.false_eq_true, ↓reduceIte]
  have hx10 : x10 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | contradiction
  subst hx10; simp [List.idxOf_cons_self, rotPos]

/-- Fast zero-index finder on a 9-element list. -/
def zeroIdx9 : Word → Nat
  | [x0, x1, x2, x3, x4, x5, x6, x7, _] =>
    if Nat.beq x0 0 then 0
    else if Nat.beq x1 0 then 1
    else if Nat.beq x2 0 then 2
    else if Nat.beq x3 0 then 3
    else if Nat.beq x4 0 then 4
    else if Nat.beq x5 0 then 5
    else if Nat.beq x6 0 then 6
    else if Nat.beq x7 0 then 7
    else 8
  | w => w.idxOf 0

/-- Witness `(u, j, m, rev)` for an 11-word by deleting its first ordinary cyclic unit pair. -/
def delOrdWitness (w : Word) : Option (Word × Nat × Nat × Bool) :=
  match findUnitIdx w with
  | none => none
  | some i =>
    match rotPos i w with
    | a :: b :: rest =>
      let m := if Nat.ble a b then a else b
      let rev := Nat.blt b a
      let uRaw := rest.map fun x => if Nat.ble m x then x - 2 else x
      let z := zeroIdx9 uRaw
      let u := canon9 uRaw
      let j := if Nat.beq z 0 then 0 else 9 - z
      some (u, j, m, rev)
    | _ => none

/-- Every adjacent cyclic pair of `w` has modular unit difference iff it is `{10, 0}`. -/
def soleWrapUnitPair (w : Word) : Bool :=
  let pairs := adjPairs w
  let hasWrap := pairs.any fun (a, b) => (Nat.beq a 10 && Nat.beq b 0) || (Nat.beq a 0 && Nat.beq b 10)
  let noOrd := pairs.all fun (a, b) => !(Nat.beq (a + 1) b || Nat.beq (b + 1) a)
  hasWrap && noOrd

def allOrdParams : List (Nat × Nat × Bool) :=
  (List.range 9).flatMap fun j =>
    (List.range 10).flatMap fun m =>
      [false, true].map fun rev => (j, m, rev)

def allWrapParams : List (Nat × Bool) :=
  (List.range 9).flatMap fun j =>
    [false, true].map fun rev => (j, rev)

def mkOrdFast (u : Word) (p : Nat × Nat × Bool) : Word :=
  canon11 (tPlusFast u p.1 p.2.1 p.2.2)

def mkWrapFast (u : Word) (p : Nat × Bool) : Word :=
  canon11 (rotHeight (canon11 (tPlusFast u p.1 9 p.2)))

def mkOrd (u : Word) (p : Nat × Nat × Bool) : Word :=
  fromZero (tPlusAt u p.1 p.2.1 p.2.2)

def mkWrap (u : Word) (p : Nat × Bool) : Word :=
  fromZero (rotHeight (fromZero (tPlusAt u p.1 9 p.2)))

private theorem zero_mem_tPlusAt {u : Word} (h0 : 0 ∈ u) (j m : Nat) (_hj : j ≤ u.length) (rev : Bool) :
    0 ∈ tPlusAt u j m rev := by
  unfold tPlusAt
  by_cases hm : m = 0
  · subst hm
    simp only [List.mem_append]
    left; right; cases rev <;> simp
  · have h0' : 0 ∈ u.map (gShift m) := by
      refine List.mem_map.mpr ⟨0, h0, ?_⟩
      simp [gShift, Nat.pos_of_ne_zero hm]
    have hsp := List.take_append_drop j (u.map (gShift m))
    rw [← hsp, List.mem_append] at h0'
    simp only [List.mem_append]
    rcases h0' with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

private theorem zero_mem_rotHeight11 {w : Word} (hw : w.length = 11) (h10 : 10 ∈ w) :
    0 ∈ rotHeight w := by
  unfold rotHeight
  rw [hw]
  exact List.mem_map.mpr ⟨10, h10, rfl⟩

private theorem mkOrdFast_eq {u : Word} (hlen : u.length = 9) (h0 : 0 ∈ u) (p : Nat × Nat × Bool)
    (hj : p.1 < 9) : mkOrdFast u p = mkOrd u p := by
  unfold mkOrdFast mkOrd
  rw [tPlusFast_eq_tPlusAt]
  exact canon11_eq_fromZero _ (by rw [tPlusAt_length _ _ _ _ (by omega), hlen])
    (zero_mem_tPlusAt h0 p.1 p.2.1 (by omega) p.2.2)

private theorem mkWrapFast_eq {u : Word} (hlen : u.length = 9) (h0 : 0 ∈ u) (p : Nat × Bool)
    (hj : p.1 < 9) : mkWrapFast u p = mkWrap u p := by
  unfold mkWrapFast mkWrap
  rw [tPlusFast_eq_tPlusAt]
  have hw1 : (tPlusAt u p.1 9 p.2).length = 11 := by rw [tPlusAt_length _ _ _ _ (by omega), hlen]
  have hz1 : 0 ∈ tPlusAt u p.1 9 p.2 := zero_mem_tPlusAt h0 p.1 9 (by omega) p.2
  rw [canon11_eq_fromZero _ hw1 hz1]
  have h10 : 10 ∈ fromZero (tPlusAt u p.1 9 p.2) := by
    have h10' : 10 ∈ tPlusAt u p.1 9 p.2 := by
      unfold tPlusAt; simp only [List.mem_append]; left; right; cases p.2 <;> simp
    unfold fromZero
    have hp : 0 < (tPlusAt u p.1 9 p.2).length := by omega
    rw [rotPos_eq_drop_append_take _ _ hp, List.mem_append]
    have hsp := List.take_append_drop ((tPlusAt u p.1 9 p.2).idxOf 0 % (tPlusAt u p.1 9 p.2).length)
      (tPlusAt u p.1 9 p.2)
    rw [← hsp, List.mem_append] at h10'
    exact h10'.symm
  have hw2 : (fromZero (tPlusAt u p.1 9 p.2)).length = 11 := by
    unfold fromZero; rw [rotPos_length, hw1]
  exact canon11_eq_fromZero _ (by rw [rotHeight_length, hw2]) (zero_mem_rotHeight11 hw2 h10)

def ordParamsOf (u : Word) : List (Nat × Nat × Bool) :=
  allOrdParams.filter fun p => delOrdWitness (mkOrdFast u p) == some (u, p.1, p.2.1, p.2.2)

def extraParamsOf (u : Word) : List (Nat × Bool) :=
  allWrapParams.filter fun p => (delOrdWitness (mkWrapFast u p)).isNone

def ordOf (u : Word) : List Word := (ordParamsOf u).map (mkOrd u)
def extraOf (u : Word) : List Word := (extraParamsOf u).map (mkWrap u)

def ordSet (orb : List Word) : List Word := orb.flatMap ordOf
def wrapSet (orb : List Word) : List Word := orb.flatMap extraOf
def closedSet (orb : List Word) : List Word := ordSet orb ++ wrapSet orb

/-- Mathematical predicate for membership in the ordinary insertion set `T⁺(orb)` (zero-initial). -/
def IsOrdinaryInsertion (orb : List Word) (w : Word) : Prop :=
  ∃ u ∈ orb, ∃ j < 9, ∃ m ≤ 9, ∃ rev : Bool, w = fromZero (tPlusAt u j m rev)

/-- Dihedral closure of a set of zero-initial words under `fromZero ∘ rotHeight` and `fromZero ∘ symWord`. -/
inductive InDihedralClosure (S : Word → Prop) : Word → Prop
  | base {w} : S w → InDihedralClosure S w
  | rot {w} : InDihedralClosure S w → InDihedralClosure S (fromZero (rotHeight w))
  | sym {w} : InDihedralClosure S w → InDihedralClosure S (fromZero (symWord w))

/-- Fast `O(1)` check that `w` lies in `ordSet orb` or `wrapSet orb`. -/
def checkClosedMember (orb : List Word) (w : Word) : Bool :=
  match delOrdWitness w with
  | some (u, j, m, rev) =>
    memWordFast u orb && Nat.blt j 9 && Nat.ble m 9 && List.beq (mkOrdFast u (j, m, rev)) w
  | none =>
    match delOrdWitness (rotHeight w) with
    | some (u, j, 0, rev) =>
      memWordFast u orb && Nat.blt j 9 && List.beq (mkWrapFast u (j, rev)) w
    | _ => false

/-- Single-pass per-orbit-word kernel check (`~180 + 18` iterations, zero sorting). -/
def checkBucket (orb : List Word) (u : Word) : Bool :=
  let ordFold := allOrdParams.foldl (fun (acc : Nat × Bool) p =>
    if !acc.2 then acc
    else
      let w := mkOrdFast u p
      match delOrdWitness w with
      | some (u', j', m', rev') =>
        let okBase := List.beq u' u && Nat.blt j' 9 && Nat.ble m' 9 &&
          List.beq (mkOrdFast u (j', m', rev')) w
        let isCanon := List.beq u' u && Nat.beq j' p.1 && Nat.beq m' p.2.1 && (rev' == p.2.2)
        if isCanon then
          let okClose := checkClosedMember orb (canon11 (rotHeight w)) &&
            checkClosedMember orb (canon11 (symWord w))
          (acc.1 + 1, okBase && okClose)
        else
          (acc.1, okBase)
      | none => (acc.1, false)) (0, true)
  let wrapFold := allWrapParams.foldl (fun (acc : Nat × Bool) p =>
    if !acc.2 then acc
    else
      let w := mkWrapFast u p
      match delOrdWitness w with
      | some _ => acc
      | none =>
        let okW := soleWrapUnitPair w &&
          (delOrdWitness (rotHeight w) == some (u, p.1, 0, p.2)) &&
          checkClosedMember orb (canon11 (rotHeight w)) &&
          checkClosedMember orb (canon11 (symWord w))
        (acc.1 + 1, okW)) (0, true)
  Nat.beq ordFold.1 162 && ordFold.2 && Nat.beq wrapFold.1 14 && wrapFold.2

private theorem mem_allOrdParams_iff (p : Nat × Nat × Bool) :
    p ∈ allOrdParams ↔ p.1 < 9 ∧ p.2.1 ≤ 9 := by
  rcases p with ⟨j, m, rev⟩
  simp only [allOrdParams, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', m', hm', rev', _, rfl, rfl, rfl⟩; omega
  · rintro ⟨hj, hm⟩; exact ⟨j, hj, m, by omega, rev, by cases rev <;> simp, rfl, rfl, rfl⟩

private theorem mem_allWrapParams_iff (p : Nat × Bool) :
    p ∈ allWrapParams ↔ p.1 < 9 := by
  rcases p with ⟨j, rev⟩
  simp only [allWrapParams, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', rev', _, rfl, rfl⟩; exact hj'
  · intro hj; exact ⟨j, hj, rev, by cases rev <;> simp, rfl, rfl⟩

private theorem foldl_count_and {α : Type} (L : List α) (pred : α → Bool) (ok : α → Bool)
    (init : Nat) :
    (L.foldl (fun (acc : Nat × Bool) a =>
      if !acc.2 then acc
      else if pred a then (acc.1 + 1, ok a) else (acc.1, ok a)) (init, true)).2 = true →
    (L.foldl (fun (acc : Nat × Bool) a =>
      if !acc.2 then acc
      else if pred a then (acc.1 + 1, ok a) else (acc.1, ok a)) (init, true)).1 =
      init + (L.filter pred).length ∧ ∀ a ∈ L, ok a = true := by
  induction L generalizing init with
  | nil => intro _; simp
  | cons a rest ih =>
    intro h
    simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hok_a : ok a = true := by
      cases hok : ok a
      · have hstick : ∀ (M : List α) (c : Nat),
            (M.foldl (fun (acc : Nat × Bool) x =>
              if !acc.2 then acc
              else if pred x then (acc.1 + 1, ok x) else (acc.1, ok x)) (c, false)).2 = false := by
          intro M; induction M with
          | nil => intro _; rfl
          | cons _ _ ihM => intro c; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte, ihM]
        by_cases hp : pred a = true
        · simp only [hp, ↓reduceIte, hok] at h; rw [hstick] at h; cases h
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, hok] at h; rw [hstick] at h; cases h
      · rfl
    by_cases hp : pred a = true
    · simp only [hp, ↓reduceIte, hok_a] at h
      obtain ⟨hlen, hall⟩ := ih (init + 1) h
      refine ⟨?_, ?_⟩
      · simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hok_a,
          List.filter_cons, List.length_cons, hlen]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hok_a
        · exact hall x hx'
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, hok_a] at h
      obtain ⟨hlen, hall⟩ := ih init h
      refine ⟨?_, ?_⟩
      · simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp,
          Bool.false_eq_true, hok_a, List.filter_cons, hlen]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hok_a
        · exact hall x hx'

private theorem nodup_map_of_leftInv {α β γ : Type} (L : List α) (f : α → β) (g : β → Option γ)
    (h : α → γ) (hL : L.Nodup) (hinj : ∀ a b, h a = h b → a = b)
    (hinv : ∀ a ∈ L, g (f a) = some (h a)) :
    (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have ⟨hanot, hrest⟩ := List.nodup_cons.mp hL
    refine List.nodup_cons.mpr ⟨?_, ih hrest (fun x hx => hinv x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have h1 := hinv a List.mem_cons_self
    have h2 := hinv b (List.mem_cons_of_mem a hb)
    rw [hfb] at h2
    rw [h1] at h2
    exact hanot (hinj a b (Option.some.inj h2) ▸ hb)

private theorem nodup_flatMap_tagged {α β : Type} (key : β → Option α) (L : List α)
    (f : α → List β) (hL : L.Nodup)
    (hnd : ∀ a ∈ L, (f a).Nodup)
    (htag : ∀ a ∈ L, ∀ b ∈ f a, key b = some a) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have ⟨hanot, hrest⟩ := List.nodup_cons.mp hL
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd a List.mem_cons_self,
      ih hrest (fun x hx => hnd x (List.mem_cons_of_mem a hx))
        (fun x hx => htag x (List.mem_cons_of_mem a hx)), ?_⟩
    intro b hb b' hb' heq
    subst heq
    obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb'
    have h1 := htag a List.mem_cons_self b hb
    have h2 := htag c (List.mem_cons_of_mem a hc) b hbc
    rw [h1] at h2
    exact hanot (Option.some.inj h2 ▸ hc)

private theorem length_flatMap_const {α β : Type} (L : List α) (f : α → List β) (c : Nat)
    (hc : ∀ a ∈ L, (f a).length = c) :
    (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, hc a List.mem_cons_self,
      ih (fun x hx => hc x (List.mem_cons_of_mem a hx)), List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem memWordFast_iff {w : Word} {L : List Word} :
    memWordFast w L = true ↔ w ∈ L := by
  simp only [memWordFast, List.any_eq_true, list_beq_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨w, h, rfl⟩

private theorem isPerm11_of_tPlusAt {u : Word} (hu : IsPetalWord u) (hlen : u.length = 9)
    (j m : Nat) (hj : j < 9) (hm : m ≤ 9) (rev : Bool) :
    IsPetalWord (fromZero (tPlusAt u j m rev)) ∧ (fromZero (tPlusAt u j m rev)).length = 11 := by
  have h1 : IsPetalWord (tPlusAt u j m rev) :=
    (StepM.tPlus ⟨j, m, rev, by omega, by omega, rfl⟩).preserves_isPetalWord hu
  have h2 : IsPetalWord (fromZero (tPlusAt u j m rev)) :=
    (StepM.cyclic ⟨_, rfl⟩).preserves_isPetalWord h1
  refine ⟨h2, ?_⟩
  unfold fromZero; rw [rotPos_length, tPlusAt_length _ _ _ _ (by omega), hlen]

private theorem canon11_of_petal11 {w : Word} (hw : IsPetalWord w) (hlen : w.length = 11) :
    canon11 w = fromZero w := by
  have h0 : 0 ∈ w := hw.perm_range.mem_iff.mpr (List.mem_range.mpr (by omega))
  exact canon11_eq_fromZero w hlen h0

theorem counts_of_buckets (orb : List Word)
    (hOrbNd : orb.Nodup)
    (hOrbProps : ∀ u ∈ orb, IsPetalWord u ∧ u.length = 9)
    (hBuckets : ∀ u ∈ orb, checkBucket orb u = true) :
    (ordSet orb).Nodup ∧ (ordSet orb).length = orb.length * 162 ∧
    (wrapSet orb).Nodup ∧ (wrapSet orb).length = orb.length * 14 ∧
    (closedSet orb).Nodup ∧ (closedSet orb).length = orb.length * 176 ∧
    (∀ w, w ∈ ordSet orb ↔ IsOrdinaryInsertion orb w) ∧
    (∀ w, w ∈ closedSet orb ↔ InDihedralClosure (IsOrdinaryInsertion orb) w) ∧
    (∀ w ∈ wrapSet orb, soleWrapUnitPair w = true) ∧
    (∀ w, w ∈ wrapSet orb ↔ InDihedralClosure (IsOrdinaryInsertion orb) w ∧ ¬IsOrdinaryInsertion orb w) := by
  have hAllOrdNd : allOrdParams.Nodup := by
    apply nodup_flatMap_tagged (fun p => some p.1) (List.range 9) _ List.nodup_range
    · intro j _
      apply nodup_flatMap_tagged (fun p => some p.2.1) (List.range 10) _ List.nodup_range
      · intro m _; simp
      · intro m _ p hp; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨_, _, rfl⟩; rfl
    · intro j _ p hp
      simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨_, _, _, _, rfl⟩; rfl
  have hAllWrapNd : allWrapParams.Nodup := by decide
  have h0u : ∀ u ∈ orb, 0 ∈ u := fun u hu =>
    (hOrbProps u hu).1.perm_range.mem_iff.mpr (List.mem_range.mpr (by have := (hOrbProps u hu).2; omega))
  -- Unpack each bucket's foldl into length + universal properties.
  have hBucketUnpack : ∀ u ∈ orb,
      (ordParamsOf u).length = 162 ∧
      (extraParamsOf u).length = 14 ∧
      (∀ p ∈ allOrdParams,
        match delOrdWitness (mkOrdFast u p) with
        | some (u', j', m', rev') =>
          u' = u ∧ j' < 9 ∧ m' ≤ 9 ∧ mkOrdFast u (j', m', rev') = mkOrdFast u p ∧
          (delOrdWitness (mkOrdFast u p) = some (u, p.1, p.2.1, p.2.2) →
            checkClosedMember orb (canon11 (rotHeight (mkOrdFast u p))) = true ∧
            checkClosedMember orb (canon11 (symWord (mkOrdFast u p))) = true)
        | none => False) ∧
      (∀ p ∈ extraParamsOf u,
        soleWrapUnitPair (mkWrapFast u p) = true ∧
        delOrdWitness (rotHeight (mkWrapFast u p)) = some (u, p.1, 0, p.2) ∧
        checkClosedMember orb (canon11 (rotHeight (mkWrapFast u p))) = true ∧
        checkClosedMember orb (canon11 (symWord (mkWrapFast u p))) = true) := by
    intro u hu
    have h := hBuckets u hu
    unfold checkBucket at h
    have h1 := Bool.and_eq_true_iff.mp h
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    have hOLen := Nat.beq_eq.mp h3.1
    have hOOk := h3.2
    have hWLen := Nat.beq_eq.mp h2.2
    have hWOk := h1.2
    let predO : Nat × Nat × Bool → Bool := fun p =>
      delOrdWitness (mkOrdFast u p) == some (u, p.1, p.2.1, p.2.2)
    let okO : Nat × Nat × Bool → Bool := fun p =>
      let w := mkOrdFast u p
      match delOrdWitness w with
      | some (u', j', m', rev') =>
        let okBase := List.beq u' u && Nat.blt j' 9 && Nat.ble m' 9 &&
          List.beq (mkOrdFast u (j', m', rev')) w
        let isCanon := List.beq u' u && Nat.beq j' p.1 && Nat.beq m' p.2.1 && (rev' == p.2.2)
        if isCanon then
          okBase && (checkClosedMember orb (canon11 (rotHeight w)) &&
            checkClosedMember orb (canon11 (symWord w)))
        else okBase
      | none => false
    have hFoldOEq : allOrdParams.foldl (fun (acc : Nat × Bool) p =>
          if !acc.2 then acc
          else
            let w := mkOrdFast u p
            match delOrdWitness w with
            | some (u', j', m', rev') =>
              let okBase := List.beq u' u && Nat.blt j' 9 && Nat.ble m' 9 &&
                List.beq (mkOrdFast u (j', m', rev')) w
              let isCanon := List.beq u' u && Nat.beq j' p.1 && Nat.beq m' p.2.1 && (rev' == p.2.2)
              if isCanon then
                let okClose := checkClosedMember orb (canon11 (rotHeight w)) &&
                  checkClosedMember orb (canon11 (symWord w))
                (acc.1 + 1, okBase && okClose)
              else (acc.1, okBase)
            | none => (acc.1, false)) (0, true) =
        allOrdParams.foldl (fun (acc : Nat × Bool) p =>
          if !acc.2 then acc
          else if predO p then (acc.1 + 1, okO p) else (acc.1, okO p)) (0, true) := by
      refine congrArg (fun f => allOrdParams.foldl f (0, true)) (funext fun acc => funext fun p => ?_)
      by_cases ha : acc.2 = true
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, predO, okO]
        cases hw : delOrdWitness (mkOrdFast u p) with
        | none => simp
        | some q =>
          rcases q with ⟨u', j', m', rev'⟩
          have hcond : (some (u', j', m', rev') == some (u, p.1, p.2.1, p.2.2)) =
              (List.beq u' u && Nat.beq j' p.1 && Nat.beq m' p.2.1 && (rev' == p.2.2)) := by
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
              list_beq_eq, Nat.beq_eq]
            constructor
            · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
          rw [hcond]
          by_cases hc : (List.beq u' u && Nat.beq j' p.1 && Nat.beq m' p.2.1 && (rev' == p.2.2)) = true <;>
            simp [hc]
      · simp [ha]
    rw [hFoldOEq] at hOLen hOOk
    obtain ⟨hOcnt, hOall⟩ := foldl_count_and allOrdParams predO okO 0 hOOk
    let predW : Nat × Bool → Bool := fun p => (delOrdWitness (mkWrapFast u p)).isNone
    let okW : Nat × Bool → Bool := fun p =>
      let w := mkWrapFast u p
      match delOrdWitness w with
      | some _ => true
      | none =>
        soleWrapUnitPair w &&
        (delOrdWitness (rotHeight w) == some (u, p.1, 0, p.2)) &&
        checkClosedMember orb (canon11 (rotHeight w)) &&
        checkClosedMember orb (canon11 (symWord w))
    have hFoldWEq : allWrapParams.foldl (fun (acc : Nat × Bool) p =>
          if !acc.2 then acc
          else
            let w := mkWrapFast u p
            match delOrdWitness w with
            | some _ => acc
            | none =>
              let okW := soleWrapUnitPair w &&
                (delOrdWitness (rotHeight w) == some (u, p.1, 0, p.2)) &&
                checkClosedMember orb (canon11 (rotHeight w)) &&
                checkClosedMember orb (canon11 (symWord w))
              (acc.1 + 1, okW)) (0, true) =
        allWrapParams.foldl (fun (acc : Nat × Bool) p =>
          if !acc.2 then acc
          else if predW p then (acc.1 + 1, okW p) else (acc.1, okW p)) (0, true) := by
      refine congrArg (fun f => allWrapParams.foldl f (0, true)) (funext fun acc => funext fun p => ?_)
      by_cases ha : acc.2 = true
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, predW, okW]
        cases hw : delOrdWitness (mkWrapFast u p) with
        | none => simp
        | some q =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          cases acc; simp at ha; subst ha; rfl
      · simp [ha]
    rw [hFoldWEq] at hWLen hWOk
    obtain ⟨hWcnt, hWall⟩ := foldl_count_and allWrapParams predW okW 0 hWOk
    refine ⟨by change (allOrdParams.filter predO).length = 162; omega,
            by change (allWrapParams.filter predW).length = 14; omega, ?_, ?_⟩
    · intro p hp
      have h1 := hOall p hp
      dsimp only [okO] at h1
      cases hw : delOrdWitness (mkOrdFast u p) with
      | none => rw [hw] at h1; cases h1
      | some q =>
        rcases q with ⟨u', j', m', rev'⟩
        rw [hw] at h1
        dsimp only at h1 ⊢
        cases hc : (List.beq u' u && Nat.beq j' p.1 && Nat.beq m' p.2.1 && (rev' == p.2.2))
        · rw [hc] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          simp only [Bool.and_eq_true, list_beq_eq, Nat.blt_eq, Nat.ble_eq] at h1
          refine ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2, fun heq => ?_⟩
          exfalso
          cases heq
          have htr : (List.beq u u && Nat.beq p.1 p.1 && Nat.beq p.2.1 p.2.1 && (p.2.2 == p.2.2)) = true := by
            simp [list_beq_eq]
          rw [htr] at hc; cases hc
        · rw [hc] at h1; simp only [↓reduceIte] at h1
          simp only [Bool.and_eq_true, list_beq_eq, Nat.blt_eq, Nat.ble_eq] at h1
          exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, fun _ => h1.2⟩
    · intro p hp
      rw [extraParamsOf, List.mem_filter, Option.isNone_iff_eq_none] at hp
      have h1 := hWall p hp.1
      dsimp only [okW] at h1
      rw [hp.2] at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  have hOrdLen : ∀ u ∈ orb, (ordOf u).length = 162 := fun u hu => by
    rw [ordOf, List.length_map]; exact (hBucketUnpack u hu).1
  have hWrapLen : ∀ u ∈ orb, (extraOf u).length = 14 := fun u hu => by
    rw [extraOf, List.length_map]; exact (hBucketUnpack u hu).2.1
  have hOrdFastEq : ∀ u ∈ orb, ∀ p ∈ allOrdParams, mkOrdFast u p = mkOrd u p := fun u hu p hp =>
    mkOrdFast_eq (hOrbProps u hu).2 (h0u u hu) p ((mem_allOrdParams_iff p).mp hp).1
  have hWrapFastEq : ∀ u ∈ orb, ∀ p ∈ allWrapParams, mkWrapFast u p = mkWrap u p := fun u hu p hp =>
    mkWrapFast_eq (hOrbProps u hu).2 (h0u u hu) p ((mem_allWrapParams_iff p).mp hp)
  have hOrdNd : ∀ u ∈ orb, (ordOf u).Nodup := fun u hu => by
    apply nodup_map_of_leftInv (ordParamsOf u) (mkOrd u) delOrdWitness
      (fun p => (u, p.1, p.2.1, p.2.2)) (hAllOrdNd.filter _)
    · rintro ⟨j1, m1, r1⟩ ⟨j2, m2, r2⟩ heq; cases heq; rfl
    · intro p hp
      rw [ordParamsOf, List.mem_filter, beq_iff_eq] at hp
      rw [← hOrdFastEq u hu p hp.1]
      exact hp.2
  have hWrapNd : ∀ u ∈ orb, (extraOf u).Nodup := fun u hu => by
    apply nodup_map_of_leftInv (extraParamsOf u) (mkWrap u) (fun w => delOrdWitness (rotHeight w))
      (fun p => (u, p.1, 0, p.2)) (hAllWrapNd.filter _)
    · rintro ⟨j1, r1⟩ ⟨j2, r2⟩ heq; cases heq; rfl
    · intro p hp
      have hp1 : p ∈ allWrapParams := (List.mem_filter.mp hp).1
      rw [← hWrapFastEq u hu p hp1]
      exact ((hBucketUnpack u hu).2.2.2 p hp).2.1
  have hOrdTag : ∀ u ∈ orb, ∀ w ∈ ordOf u, (delOrdWitness w).map Prod.fst = some u := by
    intro u hu w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    rw [ordParamsOf, List.mem_filter, beq_iff_eq] at hp
    rw [← hOrdFastEq u hu p hp.1, hp.2]; rfl
  have hWrapNone : ∀ u ∈ orb, ∀ w ∈ extraOf u, delOrdWitness w = none := by
    intro u hu w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    rw [extraParamsOf, List.mem_filter, Option.isNone_iff_eq_none] at hp
    rw [← hWrapFastEq u hu p hp.1]
    exact hp.2
  have hWrapTag : ∀ u ∈ orb, ∀ w ∈ extraOf u, (delOrdWitness (rotHeight w)).map Prod.fst = some u := by
    intro u hu w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    have hp1 : p ∈ allWrapParams := (List.mem_filter.mp hp).1
    rw [← hWrapFastEq u hu p hp1, ((hBucketUnpack u hu).2.2.2 p hp).2.1]; rfl
  have hOrdSetNd : (ordSet orb).Nodup :=
    nodup_flatMap_tagged (fun w => (delOrdWitness w).map Prod.fst) orb ordOf hOrbNd hOrdNd hOrdTag
  have hWrapSetNd : (wrapSet orb).Nodup :=
    nodup_flatMap_tagged (fun w => (delOrdWitness (rotHeight w)).map Prod.fst) orb extraOf hOrbNd hWrapNd hWrapTag
  have hOrdSetLen : (ordSet orb).length = orb.length * 162 := length_flatMap_const orb ordOf 162 hOrdLen
  have hWrapSetLen : (wrapSet orb).length = orb.length * 14 := length_flatMap_const orb extraOf 14 hWrapLen
  have hDisj : ∀ w ∈ ordSet orb, w ∉ wrapSet orb := by
    intro w hwO hwW
    obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hwO
    obtain ⟨v, hv, hwv⟩ := List.mem_flatMap.mp hwW
    have h1 := hOrdTag u hu w hwu
    have h2 := hWrapNone v hv w hwv
    rw [h2] at h1; cases h1
  have hClosedNd : (closedSet orb).Nodup :=
    List.nodup_append.mpr ⟨hOrdSetNd, hWrapSetNd, fun a ha b hb heq => hDisj a ha (heq ▸ hb)⟩
  have hClosedLen : (closedSet orb).length = orb.length * 176 := by
    rw [closedSet, List.length_append, hOrdSetLen, hWrapSetLen]; omega
  have hOrdSpec : ∀ w, w ∈ ordSet orb ↔ IsOrdinaryInsertion orb w := by
    intro w
    constructor
    · intro hw
      obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hw
      obtain ⟨⟨j, m, rev⟩, hp, rfl⟩ := List.mem_map.mp hwu
      rw [ordParamsOf, List.mem_filter] at hp
      obtain ⟨hj, hm⟩ := (mem_allOrdParams_iff (j, m, rev)).mp hp.1
      exact ⟨u, hu, j, hj, m, hm, rev, rfl⟩
    · rintro ⟨u, hu, j, hj, m, hm, rev, rfl⟩
      have hp_mem : (j, m, rev) ∈ allOrdParams := (mem_allOrdParams_iff _).mpr ⟨hj, hm⟩
      have hchk := (hBucketUnpack u hu).2.2.1 (j, m, rev) hp_mem
      cases hwit : delOrdWitness (mkOrdFast u (j, m, rev)) with
      | none => rw [hwit] at hchk; exact hchk.elim
      | some q =>
        rcases q with ⟨u', j', m', rev'⟩
        rw [hwit] at hchk
        obtain ⟨hu', hj', hm', heq, _⟩ := hchk
        rw [hu'] at hwit
        have hp'_mem : (j', m', rev') ∈ allOrdParams := (mem_allOrdParams_iff _).mpr ⟨hj', hm'⟩
        refine List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨(j', m', rev'), ?_, ?_⟩⟩
        · rw [ordParamsOf, List.mem_filter, beq_iff_eq]
          exact ⟨hp'_mem, by rw [heq, hwit]⟩
        · rw [← hOrdFastEq u hu _ hp'_mem, heq, hOrdFastEq u hu _ hp_mem]; rfl
  have hClosedCheck : ∀ w, checkClosedMember orb w = true → w ∈ closedSet orb := by
    intro w h
    unfold checkClosedMember at h
    cases hwit : delOrdWitness w with
    | some q =>
      rcases q with ⟨u, j, m, rev⟩
      rw [hwit] at h
      simp only [Bool.and_eq_true, memWordFast_iff, Nat.blt_eq, Nat.ble_eq, list_beq_eq] at h
      obtain ⟨⟨⟨hu, hj⟩, hm⟩, heq⟩ := h
      rw [hOrdFastEq u hu (j, m, rev) ((mem_allOrdParams_iff _).mpr ⟨hj, hm⟩)] at heq
      exact List.mem_append_left _ ((hOrdSpec w).mpr ⟨u, hu, j, hj, m, hm, rev, heq.symm⟩)
    | none =>
      rw [hwit] at h
      cases hrot : delOrdWitness (rotHeight w) with
      | none => rw [hrot] at h; cases h
      | some q =>
        rcases q with ⟨u, j, m, rev⟩
        rw [hrot] at h
        cases m with
        | succ _ => cases h
        | zero =>
          simp only [Bool.and_eq_true, memWordFast_iff, Nat.blt_eq, list_beq_eq] at h
          obtain ⟨⟨hu, hj⟩, heq⟩ := h
          have hp_mem : (j, rev) ∈ allWrapParams := (mem_allWrapParams_iff _).mpr hj
          have hfeq := hWrapFastEq u hu (j, rev) hp_mem
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨(j, rev), ?_, ?_⟩⟩)
          · rw [extraParamsOf, List.mem_filter, Option.isNone_iff_eq_none]
            exact ⟨hp_mem, by rw [heq, hwit]⟩
          · rw [← hfeq, heq]
  have hClosedPetal : ∀ w ∈ closedSet orb, IsPetalWord w ∧ w.length = 11 := by
    intro w hw
    rw [closedSet, List.mem_append] at hw
    rcases hw with hwO | hwW
    · obtain ⟨u, hu, j, hj, m, hm, rev, rfl⟩ := (hOrdSpec w).mp hwO
      exact isPerm11_of_tPlusAt (hOrbProps u hu).1 (hOrbProps u hu).2 j m hj hm rev
    · obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hwW
      obtain ⟨⟨j, rev⟩, hp, rfl⟩ := List.mem_map.mp hwu
      have hj := (mem_allWrapParams_iff (j, rev)).mp (List.mem_filter.mp hp).1
      obtain ⟨h1, hl1⟩ := isPerm11_of_tPlusAt (hOrbProps u hu).1 (hOrbProps u hu).2 j 9 hj (Nat.le_refl 9) rev
      have h2 := StepM.preserves_isPetalWord h1 .rot
      have h3 : IsPetalWord (mkWrap u (j, rev)) := StepM.preserves_isPetalWord h2 (.cyclic ⟨_, rfl⟩)
      refine ⟨h3, ?_⟩
      change (fromZero (rotHeight (fromZero (tPlusAt u j 9 rev)))).length = 11
      rw [fromZero, rotPos_length, rotHeight_length, hl1]
  have hClosedSpec : ∀ w, w ∈ closedSet orb ↔ InDihedralClosure (IsOrdinaryInsertion orb) w := by
    intro w
    constructor
    · intro hw
      rw [closedSet, List.mem_append] at hw
      rcases hw with hwO | hwW
      · exact .base ((hOrdSpec w).mp hwO)
      · obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hwW
        obtain ⟨⟨j, rev⟩, hp, rfl⟩ := List.mem_map.mp hwu
        rw [extraParamsOf, List.mem_filter] at hp
        have hj := (mem_allWrapParams_iff (j, rev)).mp hp.1
        exact .rot (.base ⟨u, hu, j, hj, 9, Nat.le_refl 9, rev, rfl⟩)
    · intro h
      induction h with
      | base h0 => exact List.mem_append_left _ ((hOrdSpec _).mpr h0)
      | rot _ ih =>
        obtain ⟨hpw, hlw⟩ := hClosedPetal _ ih
        have hrot_eq : fromZero (rotHeight _) = canon11 (rotHeight _) :=
          (canon11_of_petal11 (StepM.preserves_isPetalWord hpw .rot) (by rw [rotHeight_length, hlw])).symm
        rw [hrot_eq]
        rw [closedSet, List.mem_append] at ih
        rcases ih with ihO | ihW
        · obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp ihO
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hwu
          rw [ordParamsOf, List.mem_filter, beq_iff_eq] at hp
          have hchk := (hBucketUnpack u hu).2.2.1 p hp.1
          rw [hp.2] at hchk
          rw [← hOrdFastEq u hu p hp.1]
          exact hClosedCheck _ (hchk.2.2.2.2 rfl).1
        · obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp ihW
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hwu
          have hp1 := (List.mem_filter.mp hp).1
          rw [← hWrapFastEq u hu p hp1]
          exact hClosedCheck _ ((hBucketUnpack u hu).2.2.2 p hp).2.2.1
      | sym _ ih =>
        obtain ⟨hpw, hlw⟩ := hClosedPetal _ ih
        have hsym_eq : fromZero (symWord _) = canon11 (symWord _) :=
          (canon11_of_petal11 (StepM.preserves_isPetalWord hpw .sym) (by rw [symWord_length, hlw])).symm
        rw [hsym_eq]
        rw [closedSet, List.mem_append] at ih
        rcases ih with ihO | ihW
        · obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp ihO
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hwu
          rw [ordParamsOf, List.mem_filter, beq_iff_eq] at hp
          have hchk := (hBucketUnpack u hu).2.2.1 p hp.1
          rw [hp.2] at hchk
          rw [← hOrdFastEq u hu p hp.1]
          exact hClosedCheck _ (hchk.2.2.2.2 rfl).2
        · obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp ihW
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hwu
          have hp1 := (List.mem_filter.mp hp).1
          rw [← hWrapFastEq u hu p hp1]
          exact hClosedCheck _ ((hBucketUnpack u hu).2.2.2 p hp).2.2.2
  refine ⟨hOrdSetNd, hOrdSetLen, hWrapSetNd, hWrapSetLen, hClosedNd, hClosedLen,
    hOrdSpec, hClosedSpec, ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hwu
    have hp1 := (List.mem_filter.mp hp).1
    rw [← hWrapFastEq u hu p hp1]
    exact ((hBucketUnpack u hu).2.2.2 p hp).1
  · intro w
    rw [← hClosedSpec w, ← hOrdSpec w, closedSet, List.mem_append]
    constructor
    · intro hwW; exact ⟨Or.inr hwW, fun hwO => hDisj w hwO hwW⟩
    · rintro ⟨hwO | hwW, hnotO⟩
      · exact (hnotO hwO).elim
      · exact hwW

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem f_buckets_ok : ∀ u ∈ fOrbitLit, checkBucket fOrbitLit u = true := by
  have cert : (List.range 9).all (fun i => checkBucket fOrbitLit (fOrbitLit[i]!)) = true := by
    simp only [show List.range 9 = [0,1,2,3,4,5,6,7,8] from rfl, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
  simp only [List.all_eq_true, List.mem_range] at cert
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hi9 : i < 9 := by simpa [fOrbitLit] using hi
  simpa only [getElem!_pos fOrbitLit i hi] using cert i hi9

/-- Exact ordinary-insertion and dihedral-closure counts for `f`: 1,458 / 126 / 1,584,
    with `{10, 0}` as the sole modular unit pair on every extra word. -/
theorem f_counts :
    (ordSet Row.E.members).Nodup ∧ (ordSet Row.E.members).length = 1458 ∧
    (wrapSet Row.E.members).Nodup ∧ (wrapSet Row.E.members).length = 126 ∧
    (closedSet Row.E.members).Nodup ∧ (closedSet Row.E.members).length = 1584 ∧
    (∀ w, w ∈ ordSet Row.E.members ↔ IsOrdinaryInsertion Row.E.members w) ∧
    (∀ w, w ∈ closedSet Row.E.members ↔ InDihedralClosure (IsOrdinaryInsertion Row.E.members) w) ∧
    (∀ w ∈ wrapSet Row.E.members, soleWrapUnitPair w = true) ∧
    (∀ w, w ∈ wrapSet Row.E.members ↔
      InDihedralClosure (IsOrdinaryInsertion Row.E.members) w ∧
      ¬IsOrdinaryInsertion Row.E.members w) := by
  rw [fOrbitLit_eq]
  have hnd : fOrbitLit.Nodup := by decide
  have hprops : ∀ u ∈ fOrbitLit, IsPetalWord u ∧ u.length = 9 := by
    have hb : ∀ u ∈ fOrbitLit, isPetalWordB u = true ∧ u.length = 9 := by decide
    intro u hu; exact ⟨(isPetalWordB_true_iff u).mp (hb u hu).1, (hb u hu).2⟩
  have h := counts_of_buckets fOrbitLit hnd hprops f_buckets_ok
  simpa [show fOrbitLit.length = 9 from rfl] using h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem gamma_buckets_ok : ∀ u ∈ orbitGamma, checkBucket orbitGamma u = true := by
  have cert : (List.range 18).all (fun i => checkBucket orbitGamma (orbitGamma[i]!)) = true := by
    simp only [show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
  simp only [List.all_eq_true, List.mem_range] at cert
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hi18 : i < 18 := by simpa [orbitGamma] using hi
  simpa only [getElem!_pos orbitGamma i hi] using cert i hi18

/-- Exact ordinary-insertion and dihedral-closure counts for `γ`: 2,916 / 252 / 3,168,
    with `{10, 0}` as the sole modular unit pair on every extra word. -/
theorem gamma_counts :
    (ordSet orbitGamma).Nodup ∧ (ordSet orbitGamma).length = 2916 ∧
    (wrapSet orbitGamma).Nodup ∧ (wrapSet orbitGamma).length = 252 ∧
    (closedSet orbitGamma).Nodup ∧ (closedSet orbitGamma).length = 3168 ∧
    (∀ w, w ∈ ordSet orbitGamma ↔ IsOrdinaryInsertion orbitGamma w) ∧
    (∀ w, w ∈ closedSet orbitGamma ↔ InDihedralClosure (IsOrdinaryInsertion orbitGamma) w) ∧
    (∀ w ∈ wrapSet orbitGamma, soleWrapUnitPair w = true) ∧
    (∀ w, w ∈ wrapSet orbitGamma ↔
      InDihedralClosure (IsOrdinaryInsertion orbitGamma) w ∧
      ¬IsOrdinaryInsertion orbitGamma w) := by
  have hnd : orbitGamma.Nodup := by decide
  have hprops : ∀ u ∈ orbitGamma, IsPetalWord u ∧ u.length = 9 := by
    have hb : ∀ u ∈ orbitGamma, isPetalWordB u = true ∧ u.length = 9 := by decide
    intro u hu; exact ⟨(isPetalWordB_true_iff u).mp (hb u hu).1, (hb u hu).2⟩
  have h := counts_of_buckets orbitGamma hnd hprops gamma_buckets_ok
  simpa [show orbitGamma.length = 18 from rfl] using h

end InsertionCounts
end HardPetal
