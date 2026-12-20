import ShieldExchange

/-! Interpreter for the four fixed-cut certificates printed in S1.
X takes a base height, D the lower of the two deleted heights.
The equality check on the whole word excludes deletion at the seam. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {z B : Nat} {p q t : Word}

inductive Op where
  | I (j m : Nat) (rev : Bool)
  | D (a : Nat)
  | X (a m w : Nat)

def next (p : Word) : Op → Option Word
  | .I j m rev =>
    if j≤p.length ∧ m≤p.length then some (tPlusAt p j m rev) else none
  | .D a =>
    let j := min (p.idxOf a) (p.idxOf (a+1))
    let l := p.take j
    let r := p.drop (j+2)
    if a+1<p.length ∧ a∉l++r ∧ a+1∉l++r ∧
        (p=l++a::(a+1)::r ∨ p=l++(a+1)::a::r) then
      some ((l++r).map (shrink a (a+1)))
    else none
  | .X a m w =>
    let j := p.idxOf a
    let l := p.take j
    let r := p.drop (j+1)
    if p=l++a::r ∧ l.length%2=0 ∧ r.length%2=0 ∧ 5≤p.length ∧
        isValidXMW (pairsAdj (r++l)) p.length m w then
      some (p.map (swapMW m w))
    else none

theorem next_sound (e : z∉t) (hz : z≤t.length) (ev : t.length%2=0)
    (hp : p.length≤B) (hq : q.length≤B) (o : Op) (h : next p o = some q) :
    Plain (B+t.length) (surround z t p) (surround z t q) := by
  cases o with
  | I j m rev =>
    rw [next] at h
    split at h
    · rename_i h'
      obtain rfl := Option.some.inj h.symm
      exact .cons (by simp;omega) (.insert (lift_plus e hz h'.1 h'.2)) (.refl _ (by simp;omega))
    · contradiction
  | D a =>
    simp only [next] at h
    generalize p.take (min (p.idxOf a) (p.idxOf (a+1))) = l at h
    generalize p.drop (min (p.idxOf a) (p.idxOf (a+1))+2) = r at h
    split at h
    · rename_i h'
      obtain rfl := Option.some.inj h.symm
      rcases h' with ⟨bound,ha,hb,rfl|rfl⟩
      · exact lift_minus e (.inl rfl) (by omega) ⟨ha,hb⟩ (by omega)
      · rw [show shrink a (a+1)=shrink (a+1) a by funext i; simp [shrink]]
        exact lift_minus e (.inr rfl) (by omega) ⟨hb,ha⟩ (by omega)
    · contradiction
  | X a m w =>
    simp only [next] at h
    generalize p.take (p.idxOf a) = l at h
    generalize p.drop (p.idxOf a+1) = r at h
    split at h
    · rename_i h'
      obtain rfl := Option.some.inj h.symm
      obtain ⟨rfl,le,re,ge,ok⟩ := h'
      exact lift_exchange e hz ev le re ge ok (by omega)
    · contradiction

def run (B : Nat) (p : Word) : List Op → Option Word
  | [] => if p.length≤B then some p else none
  | o::ops =>
    if p.length≤B then (next p o).bind fun q => run B q ops else none

theorem run_bound {ops : List Op} (h : run B p ops = some q) : p.length≤B := by
  cases ops <;> rw [run] at h <;> split at h
  all_goals first | assumption | contradiction

theorem run_sound (e : z∉t) (hz : z≤t.length) (ev : t.length%2=0)
    {ops : List Op} (h : run B p ops = some q) :
    Plain (B+t.length) (surround z t p) (surround z t q) := by
  induction ops generalizing p with
  | nil =>
    have := run_bound h
    rw [run,ite_eq_left this] at h
    obtain rfl := Option.some.inj h
    exact .refl _ (by simp;omega)
  | cons o ops ih =>
    have l := run_bound h
    rw [run,ite_eq_left l] at h
    obtain ⟨u,hu,r⟩ := Option.bind_eq_some_iff.mp h
    exact (next_sound e hz ev l (run_bound r) o hu).trans (ih r)

def certified (p : Word) (ops : List Op) : Bool :=
  valid p && decide (run (p.length+4) p ops = some [0])

theorem relative {ops : List Op} (h : certified p ops) (hq : IsPetalWord (z::q)) :
    Plain ((surround z q p).length+4) (surround z q p) (z::q) := by
  have fr := (List.nodup_cons.mp hq.nodup).1
  have hz := hq.mem_lt (x:=z) (by simp)
  have ev := hq.1
  simp only [List.length_cons] at hz ev
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at h
  have k := run_sound fr (by omega) (by omega) h.2
  rw [singleton] at k
  exact k.mono (by simp;omega)

end HardPetal.Shield
#print axioms HardPetal.Shield.relative
