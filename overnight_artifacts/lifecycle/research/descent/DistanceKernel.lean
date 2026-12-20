import HardPetal.FigureEight

/-!
A distance certificate for the prefix ending at the first deletion.
No insertion and no other deletion may occur in this prefix. Reading cuts,
single height shifts and simultaneous reversal are free. One exchange costs one.
Certificates are untrusted data. The kernel checks both directions of every distance.
-/
namespace HardPetal.Distance
open FigureEight

inductive First : Word → Nat → Prop where
  | drop {p q} : TMinusAtHead p q → First p 0
  | cut {p q k} : CyclicEq p q → First q k → First p k
  | shift {p k} : First (rotHeight p) k → First p k
  | reflect {p k} : First (symWord p) k → First p k
  | exchange {p q k} : XMoveAtZero p q → First q k → First p (k+1)

/-! Compare with the original article's reachability relation, including
    arbitrary insertions and deletions. Before the first drop the bound
    p.length forbids every insertion. -/
def Shorter (p : Word) : Prop :=
  ∃ q, q.length < p.length ∧ ReachableBounded p.length p q

private theorem prepend {p q} (len : p.length = q.length) (hm : StepM p q)
    (h : Shorter q) : Shorter p := by
  obtain ⟨r, hr, he⟩ := h
  rw [← len] at hr he
  exact ⟨r, hr, .step p q r (Nat.le_refl _) hm he⟩

theorem First.shorter {p j} (f : First p j) : Shorter p := by
  induction f with
  | @drop p q hd =>
    have hl := tMinusAtHead_length hd
    exact ⟨q, by omega, .step p q q (Nat.le_refl _) (.tMinus hd) (.refl q (by omega))⟩
  | cut he _ ih => exact prepend (cyclicEq_length he) (.cyclic he) ih
  | shift _ ih => exact prepend (rotHeight_length _).symm .rot ih
  | reflect _ ih => exact prepend (symWord_length _).symm .sym ih
  | exchange hx _ ih => exact prepend (xMoveAtZero_length hx).symm (.xMove hx) ih

private theorem extract {B p q} (h : ReachableBounded B p q)
    (hp : p.length = B) (hq : q.length < B) : ∃ k, First p k := by
  induction h with
  | refl => omega
  | step p r q _ hm next ih =>
    cases hm with
    | cyclic he =>
      obtain ⟨k,hk⟩ := ih ((cyclicEq_length he).symm.trans hp) hq
      exact ⟨k,.cut he hk⟩
    | rot =>
      obtain ⟨k,hk⟩ := ih ((rotHeight_length _).trans hp) hq
      exact ⟨k,.shift hk⟩
    | sym =>
      obtain ⟨k,hk⟩ := ih ((symWord_length _).trans hp) hq
      exact ⟨k,.reflect hk⟩
    | tPlus ht =>
      obtain ⟨j,m,rev,hj,_,rfl⟩ := ht
      have hn := next.head_le
      rw [tPlusAt_length _ _ _ _ hj, hp] at hn
      omega
    | tMinus hd => exact ⟨0,.drop hd⟩
    | xMove hx =>
      obtain ⟨k,hk⟩ := ih ((xMoveAtZero_length hx).trans hp) hq
      exact ⟨k+1,.exchange hx hk⟩

theorem finite_iff_shorter (p) : (∃ j, First p j) ↔ Shorter p := by
  constructor
  · rintro ⟨j,hj⟩
    exact hj.shorter
  · rintro ⟨q,hq,h⟩
    exact extract h rfl hq

def Exact (p : Word) (k : Nat) : Prop :=
  IsPetalWord p ∧ First p k ∧ ∀ j, First p j → k ≤ j

/-- The word is a cyclic reading of one member of the list. -/
def Within (s : List Word) (p : Word) : Prop := ∃ u ∈ s, CyclicEq u p

/-- Every reading cut of every listed word has the asserted lower bound. -/
def Lower (s : List Word) (k : Nat) : Prop :=
  ∀ {p j}, First p j → Within s p → k ≤ j

theorem lower_zero (s) : Lower s 0 := fun _ _ => Nat.zero_le _

def known (s : List Word) (p : Word) := s.contains (fromZero p)

private theorem known_sound {s p} (h : known s p = true) : Within s p :=
  ⟨fromZero p, List.contains_iff_mem.mp h, cyclicEq_symm ⟨_, rfl⟩⟩

private theorem within_cut {s p q} (hp : Within s p) (hq : CyclicEq p q) :
    Within s q := by
  obtain ⟨u, hu, e⟩ := hp
  exact ⟨u, hu, cyclicEq_trans e hq⟩

def screen (s t : List Word) (k : Nat) : Bool :=
  s.all fun u =>
    known s (rotHeight u) && known s (symWord u) &&
    (List.range (u.length + 1)).all fun i =>
      let p := rotPos i u
      !hasTMinusHeadB p && (k == 0 || (exchangeAt p).all (known t))

private theorem covered {s t k} (h : screen s t k = true) {p} (hp : Within s p) :
    Within s (rotHeight p) ∧ Within s (symWord p) ∧ hasTMinusHeadB p = false ∧
      (k = 0 ∨ ∀ q, XMoveAtZero p q → Within t q) := by
  obtain ⟨u, hu, e⟩ := hp
  have hw := (cyclicEqB_true_iff u p).mpr e
  simp only [cyclicEqB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hw
  obtain ⟨i, hi, rfl⟩ := hw.2
  simp only [screen, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨hs, hr⟩, hf⟩ := h u hu
  obtain ⟨hd, hx⟩ := hf i hi
  refine ⟨?_, ?_, hd, ?_⟩
  · rw [rotHeight_rotPos]
    exact within_cut (known_sound hs) ⟨_, rfl⟩
  · exact within_cut (known_sound hr) (cyclicEq_symm (symWord_rotPos i u))
  · rcases hx with hk | hx
    · exact Or.inl hk
    · exact Or.inr fun q hq => known_sound (hx q (exchangeAt_spec.mpr hq))

theorem raise {s t k} (h : screen s t k = true) (next : Lower t k) :
    Lower s (k+1) := by
  intro p j f hp
  induction f with
  | drop hd => exact False.elim ((not_TMinusAtHead_of_false (covered h hp).2.2.1) ⟨_, hd⟩)
  | cut e _ ih => exact ih (within_cut hp e)
  | shift _ ih => exact ih (covered h hp).1
  | reflect _ ih => exact ih (covered h hp).2.1
  | exchange hx f _ =>
    apply Nat.succ_le_succ
    rcases (covered h hp).2.2.2 with h0 | hall
    · exact h0 ▸ Nat.zero_le _
    · exact next f (hall _ hx)

/-- A graph certificate can share a checked row across several lower
    bounds. The last layer still checks free closure and excludes a deletion
    at every reading cut. It need not check exchange successors. -/
theorem Lower.append {s t k} (hs : Lower s k) (ht : Lower t k) :
    Lower (s ++ t) k := by
  rintro p j f ⟨u, hu, e⟩
  rcases List.mem_append.mp hu with h | h
  · exact hs f ⟨u, h, e⟩
  · exact ht f ⟨u, h, e⟩

theorem relay {s t k} (h : screen s t 1 = true) (next : Lower t k) :
    Lower s (k+1) := by
  refine HardPetal.Distance.raise (s := s) (t := t) ?_ next
  by_cases hk : k = 0
  · subst k
    simp only [screen, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at *
    intro u hu
    have hu' := h u hu
    exact ⟨hu'.1, fun i hi => ⟨(hu'.2 i hi).1, .inl trivial⟩⟩
  · simpa [screen, hk] using h

def unitZero : Word → Bool
  | 0 :: 1 :: _ | 1 :: 0 :: _ => true
  | _ => false

def turn : Nat → Word → Word
  | 0, p => p
  | k+1, p => turn k (rotHeight p)

private theorem unturn {p j} (n) (h : First (turn n p) j) : First p j := by
  induction n generalizing p with
  | zero => exact h
  | succ _ ih => exact .shift (ih h)

def mark (p : Word) (b c : Nat) := rotPos b (turn (p.length - c) p)
def undo (p : Word) (b c : Nat) := rotPos (p.length - b) (turn c p)

def route (i h : Nat) : Word → List (Nat × Nat × Nat) → Bool
  | p, [] => decide (i < p.length ∧ h < p.length) &&
    unitZero (mark p i h) && !(deleteAt (mark p i h)).isEmpty
  | p, (b,c,w) :: rest =>
    let u := mark p b c
    let q := u.map (swapMW 0 w)
    decide (b < p.length ∧ c < p.length ∧ 2 ≤ w ∧ w + 1 < p.length) &&
    (exchangeAt u).contains q && route i h (undo q b c) rest

theorem route_sound {i h p steps} (ok : route i h p steps = true) :
    First p steps.length := by
  induction steps generalizing p with
  | nil =>
    have hn : deleteAt (mark p i h) ≠ [] := by
      intro he
      simp [route, he] at ok
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hn
    exact unturn (p.length - h) (.cut ⟨i, rfl⟩ (.drop (deleteAt_spec.mp hq)))
  | cons head rest ih =>
    rcases head with ⟨b,c,w⟩
    simp only [route, Bool.and_eq_true, List.contains_iff_mem] at ok
    have hx := exchangeAt_spec.mp ok.1.2
    have ft := ih ok.2
    apply unturn (p.length - c)
    apply First.cut (q := mark p b c) ⟨b, rfl⟩
    apply First.exchange hx
    exact unturn c (.cut ⟨_, rfl⟩ ft)

abbrev Entry := Word × Nat × Bool
def words (es : List Entry) := es.map Prod.fst

def matchWord (r : Word) (e : Entry) :=
  let (p, k, flip) := e
  isPetalWordB p && (fromZero (turn k (if flip then symWord p else p)) == r)

/-- The upper certificate is shared only after checking an actual free
    transformation from each displayed word to the chosen representative. -/
theorem certify {es r i h steps}
    (hc : es.all (matchWord r) = true)
    (hr : route i h r steps = true)
    (hl : Lower (words es) steps.length) :
    ∀ p ∈ words es, Exact p steps.length := by
  intro p hp
  refine ⟨?_, ?_, fun _ f => hl f ⟨_, hp, cyclicEq_refl _⟩⟩
  · obtain ⟨⟨w, k, f⟩, hw, rfl⟩ := List.mem_map.mp hp
    exact (isPetalWordB_true_iff _).mp (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hc _ hw)).1
  · obtain ⟨⟨w, k, f⟩, hw, rfl⟩ := List.mem_map.mp hp
    have hm := List.all_eq_true.mp hc _ hw
    simp only [matchWord, Bool.and_eq_true, beq_iff_eq] at hm
    have fr := route_sound hr
    rw [← hm.2] at fr
    have ft : First (if f then symWord w else w) steps.length :=
      unturn k (.cut ⟨_, rfl⟩ fr)
    cases f with
    | false => exact ft
    | true => exact .reflect ft

#print axioms finite_iff_shorter
#print axioms certify
#print axioms relay

end HardPetal.Distance
