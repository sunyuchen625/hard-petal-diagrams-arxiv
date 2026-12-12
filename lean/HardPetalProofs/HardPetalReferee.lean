import HardPetal.LinearFamily
import HardPetal.OmegaBlockers
import HardPetal.OmegaCandidates
/-! General first-descent lower bound for doubling words of length 4*k+1.
The public statement is `Referee.firstDescentPeak` at the end of the file.
All word, move and reachability definitions are imported from HardPetal. -/
namespace Referee
open HardPetal
open HardPetal.Omega

def old (m u v : Nat) : Prop :=
  2 ≤ u ∧ u < m ∧ 2 ≤ v ∧ v < m ∧
  (v = u+2 ∨ (u=m-1 ∧ v=3) ∨ (u=m-2 ∧ v=2))

def oldIndex (k z : Nat) := if z%2=0 then (z-2)/2 else 2*k+1+(z-3)/2
def loc (k j : Nat) (rev : Bool) (z : Nat) :=
  if z=0 then (if rev then j+1 else j)
  else if z=1 then (if rev then j else j+1)
  else let i := oldIndex k z; if i<j then i else i+2

theorem cuts (k : Nat) (hk : 2 ≤ k) :
    (¬ Paired (4*k+3) (loc k 0 true 1) (loc k 0 true (4*k+2))) ∧
    (¬ Paired (4*k+3) (loc k 1 false 1) (loc k 1 false (4*k+2))) ∧
    (¬ Paired (4*k+3) (loc k (4*k) false (4*k+1)) (loc k (4*k) false (4*k-1))) ∧
    Paired (4*k+3) (loc k (4*k) false (4*k+1)) (loc k (4*k) false 0) ∧
    ¬ Paired (4*k+3) (loc k (4*k-1) true (4*k+1)) (loc k (4*k-1) true (4*k)) := by
  simp only [loc, oldIndex, Paired, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
  repeat' first | constructor | (solve | omega) | split
  all_goals omega

theorem oldAt {k z : Nat} (hz : 2 ≤ z) (hz' : z < 4*k+3) :
    ((linearWord (2*k)).map (gShift 0))[oldIndex k z]? = some z := by
  have hb : oldIndex k z < 2*(2*k)+1 := by unfold oldIndex; split <;> omega
  simp only [List.getElem?_map, linearWord, List.getElem?_range hb, Option.map_some, gShift,
    Nat.not_lt_zero, ↓reduceIte, Option.some.injEq]
  by_cases even : z%2=0
  · rw [Nat.mod_eq_of_lt (by simp [oldIndex, even]; omega)]
    simp [oldIndex, even]; omega
  · rw [Nat.mod_eq_sub_mod (by simp [oldIndex, even]; omega), Nat.mod_eq_of_lt (by simp [oldIndex, even]; omega)]
    simp [oldIndex, even]; omega

theorem atLoc {k j z : Nat} (hj : j ≤ 4*k+1) (hz : z < 4*k+3) (rev : Bool) :
    (tPlusAt (linearWord (2*k)) j 0 rev)[loc k j rev z]? = some z := by
  have hlen : (List.take j ((linearWord (2*k)).map (gShift 0))).length = j := by
    simp only [List.length_take,List.length_map,linearWord_length]
    omega
  by_cases h0 : z=0
  · subst z
    cases rev <;> simp [tPlusAt, loc, hlen] <;>
      (repeat' first | split | simp_all | omega)
  by_cases h1 : z=1
  · subst z
    cases rev <;> simp [tPlusAt, loc, hlen] <;>
      (repeat' first | split | simp_all | omega)
  have ha := oldAt (k := k) (z := z) (by omega) hz
  cases rev <;> simp only [tPlusAt, loc, h0, h1, Bool.false_eq_true, ↓reduceIte, List.getElem?_append,
    List.length_append, hlen, List.length_cons, List.length_nil, Nat.zero_add, List.getElem?_take,
    List.getElem?_drop] <;> split <;> (repeat' first | split | exact ha | (solve | omega))
  all_goals rwa [show j + (oldIndex k z + 2 - (j+(1+1))) = oldIndex k z by omega]


def pairedHeights (k j : Nat) (rev : Bool) (s a c : Nat) : Prop :=
  let M := 4*k+3
  let b := loc k j rev s
  let i := loc k j rev a
  let t := loc k j rev c
  (Suc M i t ∧ Paired M b i) ∨ (Suc M t i ∧ Paired M b t)

/-- At the singleton basepoint, the two distinguished edges cannot both
occur in the pairing. The last two alternatives are the reflected cases. -/
theorem excludeAtSingleton (k j : Nat) (hk : 2≤k) (hj : j≤4*k+1) (rev : Bool) :
  let M := 4*k+3
  (¬ (pairedHeights k j rev 1 0 2 ∧ pairedHeights k j rev 1 (M-1) 3)) ∧
  (¬ (pairedHeights k j rev (M-2) 0 (M-4) ∧ pairedHeights k j rev (M-2) (M-3) (M-1))) ∧
  (¬ (pairedHeights k j rev 3 1 5 ∧ pairedHeights k j rev 3 2 4)) ∧
  (¬ (pairedHeights k j rev 0 1 (M-1) ∧ pairedHeights k j rev 0 (M-2) 2)) := by
  dsimp only
  have hi (z i : Nat) (h : (z%2=0 ∧ (z-2)/2=i) ∨ (z%2=1 ∧ 2*k+1+(z-3)/2=i)) :
      oldIndex k z = i := by unfold oldIndex; split <;> omega
  have nr (z : Nat) (h : 2≤z) : loc k j rev z =
      (if oldIndex k z<j then oldIndex k z else oldIndex k z+2) := by
    simp [loc,show z≠0 by omega,show z≠1 by omega]
  have om : 4*k+3-1=4*k+2 := by omega
  have tm : 4*k+3-2=4*k+1 := by omega
  have sm : 4*k+3-3=4*k := by omega
  have fm : 4*k+3-4=4*k-1 := by omega
  have a := hi 2 0 (by omega)
  have b := hi 3 (2*k+1) (by omega)
  have c := hi 4 1 (by omega)
  have d := hi 5 (2*k+2) (by omega)
  have e := hi (4*k+2) (2*k) (by omega)
  have f := hi (4*k+1) (4*k) (by omega)
  have g := hi (4*k) (2*k-1) (by omega)
  have h := hi (4*k-1) (4*k-1) (by omega)
  simp only [pairedHeights,om,tm,sm,fm,nr 2 (by omega),nr 3 (by omega),nr 4 (by omega),
    nr 5 (by omega),nr (4*k+2) (by omega),nr (4*k+1) (by omega),nr (4*k) (by omega),
    nr (4*k-1) (by omega),a,b,c,d,e,f,g,h]
  cases rev <;> simp only [loc, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff, Suc, Paired]
  all_goals repeat' first | constructor | (solve | omega) | split
  all_goals omega

private theorem pairsAdj_indices (p : Word) (e : Nat × Nat) :
    e ∈ pairsAdj p ↔ ∃ i, i+1 < p.length ∧ i%2=0 ∧ e = (p[i]!,p[i+1]!) := by
  match p with
  | [] | [_] => simp [pairsAdj]
  | x :: y :: t =>
    rw [pairsAdj, List.mem_cons, pairsAdj_indices t]
    constructor
    · rintro (rfl | ⟨i, hi, hp, rfl⟩)
      · exact ⟨0, by simp, rfl, rfl⟩
      · exact ⟨i+2, by simp; omega, by omega, rfl⟩
    · rintro ⟨i, hi, hp, he⟩
      cases i with
      | zero => exact Or.inl he
      | succ i => cases i with
        | zero => omega
        | succ i => exact Or.inr ⟨i, by simp at hi; omega, by omega, he⟩

private theorem pairsAtZero_indices (p : Word) (e : Nat × Nat) :
    e ∈ pairsAtZero p ↔ ∃ i, i+1 < p.length ∧ i%2=1 ∧ e = (p[i]!,p[i+1]!) := by
  cases p with
  | nil => simp [pairsAtZero]
  | cons x t =>
    rw [pairsAtZero, pairsAdj_indices]
    constructor
    · rintro ⟨i, hi, hp, he⟩
      exact ⟨i+1, by simp; omega, by omega, he⟩
    · rintro ⟨i, hi, hp, he⟩
      cases i with
      | zero => omega
      | succ i => exact ⟨i, by simp at hi; omega, by omega, he⟩

theorem singleWrap {a n : Nat} (ha : a<2*n) :
    a%n=(if a<n then a else a-n) := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem fromPositions {M b i : Nat} (hb : b<M) (hi : i+1<M) (ho : i%2=1) :
    Suc M ((i+b)%M) ((i+1+b)%M) ∧ Paired M b ((i+b)%M) := by
  rw [singleWrap (by omega : i+b<2*M),singleWrap (by omega : i+1+b<2*M)]
  unfold Suc Paired
  constructor <;> repeat' first | (solve | omega) | split
  all_goals omega

theorem actualPair {k j s a c : Nat} {rev : Bool} (hj : j≤4*k+1)
    (hs : s<4*k+3) (ha : a<4*k+3) (hc : c<4*k+3)
    (mem : (a,c) ∈ pairsAtZero (rotPos (loc k j rev s) (tPlusAt (linearWord (2*k)) j 0 rev))) :
    pairedHeights k j rev s a c := by
  let p := tPlusAt (linearWord (2*k)) j 0 rev
  let b := loc k j rev s
  have hj' : j≤(linearWord (2*k)).length := by simp; omega
  have hp : IsPetalWord p := (linearWord_isPetalWord _).tPlusAt j 0 hj' (by omega) rev
  have hlen : p.length=4*k+3 := by
    dsimp [p]; rw [tPlusAt_length _ _ _ _ hj', linearWord_length]; omega
  have atLoc' (z : Nat) (hz : z<4*k+3) :
      ∃ hh : loc k j rev z < p.length, p[loc k j rev z]'hh = z :=
    List.getElem?_eq_some_iff.mp (atLoc hj hz rev)
  obtain ⟨hb,_⟩ := atLoc' s hs
  have evalIdx (z i : Nat) (hz : z<4*k+3) (hi : i < (rotPos b p).length)
      (ev : (rotPos b p)[i]! = z) : loc k j rev z = (i+b)%p.length := by
    obtain ⟨hl,he⟩ := atLoc' z hz
    rw [getElem!_pos (rotPos b p) i hi, rotPos_getElem (p := p) (by omega) b i hi] at ev
    have H := congrArg (fun v => p.idxOf v) (he.trans ev.symm)
    simpa only [hp.nodup.idxOf_getElem] using H
  obtain ⟨i,hi,ho,he⟩ := (pairsAtZero_indices (rotPos b p) (a,c)).mp mem
  have eq1 := evalIdx a i ha (by omega) (Prod.ext_iff.mp he).1.symm
  have eq2 := evalIdx c (i+1) hc hi (Prod.ext_iff.mp he).2.symm
  have h' : i+1<4*k+3 := by simpa [rotPos_length, hlen] using hi
  have hb' : b<4*k+3 := by simpa [hlen, b] using hb
  unfold pairedHeights
  dsimp only
  left
  rw [eq1,eq2,hlen]
  exact fromPositions hb' h' ho


def member (k j : Nat) (rev : Bool) (s a c : Nat) : Prop :=
  let ps := pairsAtZero (rotPos (loc k j rev s) (tPlusAt (linearWord (2*k)) j 0 rev))
  (a,c) ∈ ps ∨ (c,a) ∈ ps

theorem ofMember {k j s a c : Nat} {rev : Bool} (hj : j≤4*k+1) (hs : s<4*k+3)
    (ha : a<4*k+3) (hc : c<4*k+3) (hm : member k j rev s a c) :
    pairedHeights k j rev s a c := by
  rcases hm with h|h
  · exact actualPair hj hs ha hc h
  · exact Or.symm (actualPair hj hs hc ha h)

/-- The four unordered pair exclusions in the actual list of pairs after rebasing. -/
theorem normalizedFour (k j : Nat) (hk : 2≤k) (hj : j≤4*k+1) (rev : Bool) :
  let M := 4*k+3
  (¬ (member k j rev 1 0 2 ∧ member k j rev 1 (M-1) 3)) ∧
  (¬ (member k j rev (M-2) 0 (M-4) ∧ member k j rev (M-2) (M-3) (M-1))) ∧
  (¬ (member k j rev 3 1 5 ∧ member k j rev 3 2 4)) ∧
  (¬ (member k j rev 0 1 (M-1) ∧ member k j rev 0 (M-2) 2)) := by
  obtain ⟨a,b,c,d⟩ := excludeAtSingleton k j hk hj rev
  dsimp only
  refine ⟨fun ⟨hu,hv⟩ => a ⟨?_,?_⟩, fun ⟨hu,hv⟩ => b ⟨?_,?_⟩,
          fun ⟨hu,hv⟩ => c ⟨?_,?_⟩, fun ⟨hu,hv⟩ => d ⟨?_,?_⟩⟩
  all_goals first | exact ofMember hj (by omega) (by omega) (by omega) hu |
                    exact ofMember hj (by omega) (by omega) (by omega) hv

def neighbor (M u v : Nat) := Suc M u v ∨ Suc M v u
def incIndex (j i : Nat) := if i<j then i else i+2
theorem stripOld {N j i t : Nat} (_hn : 1<N) (_hj : j≤N) (hi : i<N) (ht : t<N)
    (h : Suc (N+2) (incIndex j i) (incIndex j t)) : Suc N i t := by
  unfold incIndex at h
  unfold Suc at *
  split at h <;> split at h <;> omega

theorem stripSides {N j i t : Nat} (_hn : 1<N) (_hj : j≤N) (hi : i<N) (ht : t<N)
    (h : neighbor (N+2) j (incIndex j i) ∧ neighbor (N+2) (j+1) (incIndex j t)) :
    neighbor N i t := by
  simp only [neighbor,Suc,incIndex] at *
  repeat' first | (solve | omega) | split at h
  all_goals omega

theorem oldBound {k x : Nat} (hx : 2≤x) (hu : x<4*k+3) : oldIndex k x<4*k+1 := by
  unfold oldIndex; split <;> omega

theorem oldIndexSuc {k x y : Nat} (hk : 2≤k) (hx : 2≤x ∧ x<4*k+3) (hy : 2≤y ∧ y<4*k+3)
    (h : Suc (4*k+1) (oldIndex k x) (oldIndex k y)) : old (4*k+3) x y := by
  simp only [oldIndex,Suc,old] at *
  split at h <;> split at h <;> omega

theorem largeLoc {k j x : Nat} {rev : Bool} (hx : 2≤x) :
    loc k j rev x = incIndex j (oldIndex k x) := by
  simp [incIndex,loc,show x≠0 by omega,show x≠1 by omega]

theorem oldSelected {k j x y : Nat} {rev : Bool} (hk : 2≤k) (hj : j≤4*k+1)
    (hx : 2≤x ∧ x<4*k+3) (hy : 2≤y ∧ y<4*k+3)
    (h : neighbor (4*k+3) (loc k j rev x) (loc k j rev y)) :
    old (4*k+3) x y ∨ old (4*k+3) y x := by
  rw [largeLoc hx.1,largeLoc hy.1] at h
  have bx := oldBound hx.1 hx.2
  have by' := oldBound hy.1 hy.2
  rcases h with h|h
  · exact Or.inl (oldIndexSuc hk hx hy (stripOld (by omega) hj bx by' h))
  · exact Or.inr (oldIndexSuc hk hy hx (stripOld (by omega) hj by' bx h))

theorem bothSidesSelected {k j x y : Nat} {rev : Bool} (hk : 2≤k) (hj : j≤4*k+1)
    (hx : 2≤x ∧ x<4*k+3) (hy : 2≤y ∧ y<4*k+3)
    (h : neighbor (4*k+3) (loc k j rev 0) (loc k j rev x) ∧
         neighbor (4*k+3) (loc k j rev 1) (loc k j rev y)) :
    old (4*k+3) x y ∨ old (4*k+3) y x := by
  rw [largeLoc hx.1, largeLoc hy.1] at h
  have bx := oldBound hx.1 hx.2
  have by' := oldBound hy.1 hy.2
  have H : neighbor (4*k+1) (oldIndex k x) (oldIndex k y) := by
    cases rev
    · exact stripSides (by omega) hj bx by' h
    · exact Or.symm (stripSides (by omega) hj by' bx h.symm)
  rcases H with H|H
  · exact Or.inl (oldIndexSuc hk hx hy H)
  · exact Or.inr (oldIndexSuc hk hy hx H)

def patterns (M a b c d : Nat) : Prop :=
  (a=0 ∧ b=2 ∧ c=3 ∧ d=M-1) ∨ (a=0 ∧ b=M-4 ∧ c=M-3 ∧ d=M-1) ∨
  (a=1 ∧ b=5 ∧ c=2 ∧ d=4) ∨ (a=1 ∧ b=M-1 ∧ c=2 ∧ d=M-2)

set_option maxHeartbeats 3000000 in
/-- Sort the endpoints within each candidate and then sort the two edges
by low endpoint. Only the four displayed patterns survive. -/
theorem allCandidates {k j a b c d : Nat} {rev : Bool} (hk : 2≤k) (hj : j≤4*k+1)
    (hb : b<4*k+3) (hd : d<4*k+3) (hab : a<b) (hcd : c<d) (hac : a<c)
    (dis : b≠c ∧ b≠d) (ab : neighbor (4*k+3) (loc k j rev a) (loc k j rev b))
    (cd : neighbor (4*k+3) (loc k j rev c) (loc k j rev d))
    (cand : Candidate (4*k+3) (a,b) (c,d)) : patterns (4*k+3) a b c d := by
  by_cases cold : 2≤c
  · have w := oldSelected hk hj (by omega : 2≤c ∧ c<4*k+3) (by omega : 2≤d ∧ d<4*k+3) cd
    by_cases aold : 2≤a
    · have e := oldSelected hk hj (by omega : 2≤a ∧ a<4*k+3) (by omega : 2≤b ∧ b<4*k+3) ab
      clear ab cd dis
      rcases w with w|w <;> rcases e with e|e <;> simp only [old, Candidate, Suc] at w e cand <;> exfalso <;> omega
    · clear ab cd
      rcases w with w|w <;> simp only [old,Candidate,Suc,patterns] at w cand ⊢ <;> omega
  · have ac : a=0 ∧ c=1 := by omega
    obtain ⟨rfl,rfl⟩ := ac
    have e := bothSidesSelected hk hj (by omega : 2≤b ∧ b<4*k+3) (by omega : 2≤d ∧ d<4*k+3) ⟨ab,cd⟩
    clear ab cd
    rcases e with e|e <;> simp only [old, Candidate, Suc] at e cand <;> exfalso <;> omega


private theorem circular_spin {N r a x b : Nat} (_hr : r < N)
    (ha : a < N) (hx : x < N) (hb : b < N) (h : Circular a x b) :
    Circular (spin N r a) (spin N r x) (spin N r b) := by
  unfold Circular spin at *
  split <;> split <;> split <;> omega

private theorem separated_spin {N r : Nat} {e f : Nat × Nat} (hr : r < N)
    (he : e.1 < N ∧ e.2 < N) (hf : f.1 < N ∧ f.2 < N)
    (h : Separates e f) :
    Separates (spin N r e.1, spin N r e.2) (spin N r f.1, spin N r f.2) := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨circular_spin hr he.1 hf.1 he.2 h₁,
                   circular_spin hr he.2 hf.2 he.1 h₂⟩
  · exact Or.inr ⟨circular_spin hr he.1 hf.2 he.2 h₁,
                   circular_spin hr he.2 hf.1 he.1 h₂⟩

private theorem invalid_of_inner {a b x y m w : Nat}
    (hm : m + 2 ≤ w) (inner : samePair a b (m+1) w = true)
    (h : Separates (a,b) (x,y)) : validOtherPair m w x y = false := by
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at inner
  simp only [Separates, Circular] at h
  rcases inner with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [validOtherPair, samePair] <;> simp only [← Bool.decide_and, decide_eq_decide] <;> omega
def away (s y : Nat) (e f : Nat × Nat) : Prop :=
  y≠s ∧ y≠e.1 ∧ y≠e.2 ∧ y≠f.1 ∧ y≠f.2
def divides (e f : Nat × Nat) (s y : Nat) : Prop :=
  Separates e (s,y) ∧ Separates f (s,y)

theorem singletonIntervals {M y : Nat} (hM : 11≤M) (hy : y<M) :
    (away 1 y (0,2) (M-1,3) → divides (0,2) (M-1,3) 1 y) ∧
    (away (M-2) y (0,M-4) (M-3,M-1) → divides (0,M-4) (M-3,M-1) (M-2) y) ∧
    (away 3 y (1,5) (2,4) → divides (1,5) (2,4) 3 y) ∧
    (away 0 y (1,M-1) (M-2,2) → divides (1,M-1) (M-2,2) 0 y) := by
  simp only [away,divides,Separates,Circular]
  omega

theorem singletonBlocked {M r m w s y : Nat} {e f : Nat × Nat}
    (hr : r<M) (hm : m+2≤w) (he : e.1<M ∧ e.2<M)
    (hf : f.1<M ∧ f.2<M) (hs : s<M) (hy : y<M)
    (dist : Distinguished M r m w e f) (cut : divides e f s y) :
    validOtherPair m w (spin M r s) (spin M r y) = false := by
  rcases dist with ⟨_,h⟩ | ⟨_,h⟩
  · exact invalid_of_inner hm h (separated_spin hr hf ⟨hs,hy⟩ cut.2)
  · exact invalid_of_inner hm h (separated_spin hr he ⟨hs,hy⟩ cut.1)

def has (p : Word) (x y : Nat) := (x,y) ∈ pairsAtZero p ∨ (y,x) ∈ pairsAtZero p
theorem slot {p : Word} {x y : Nat} (h : has p x y) :
    ∃ i, i+1<p.length ∧ i%2=1 ∧ ((x=p[i]! ∧ y=p[i+1]!) ∨ (x=p[i+1]! ∧ y=p[i]!)) := by
  rcases h with h|h
  · obtain ⟨i,hi,ho,e⟩ := (pairsAtZero_indices _ _).mp h
    exact ⟨i,hi,ho,Or.inl (Prod.ext_iff.mp e)⟩
  · obtain ⟨i,hi,ho,e⟩ := (pairsAtZero_indices _ _).mp h
    exact ⟨i,hi,ho,Or.inr (Prod.ext_iff.mp e).symm⟩

theorem indexUnique {p : Word} (hp : IsPetalWord p) {i j : Nat} (hi : i<p.length) (hj : j<p.length) :
    p[i]! = p[j]! ↔ i=j := by
  rw [getElem!_pos p i hi,getElem!_pos p j hj]
  constructor
  · intro h
    have h' := congrArg (fun v => p.idxOf v) h
    simpa only [hp.nodup.idxOf_getElem] using h'
  · rintro rfl; rfl

theorem partnerUnique {p : Word} (hp : IsPetalWord p) {x y z : Nat} (h : has p x y) (g : has p x z) : y=z := by
  obtain ⟨i,hi,hoi,ei⟩ := slot h
  obtain ⟨j,hj,hoj,ej⟩ := slot g
  have a := indexUnique hp (i:=i) (j:=j) (by omega) (by omega)
  have b := indexUnique hp (i:=i) (j:=j+1) (by omega) hj
  have c := indexUnique hp (i:=i+1) (j:=j) hi (by omega)
  have d := indexUnique hp hi hj
  rcases ei with ei|ei <;> rcases ej with ej|ej <;> obtain ⟨hix,hiy⟩ := ei <;> obtain ⟨hjx,hjz⟩ := ej
  all_goals have eq := hix.symm.trans hjx
  all_goals first | (have H : i=j := by omega; subst j; exact hiy.trans hjz.symm) | omega

theorem pairBounds {p : Word} (hp : IsPetalWord p) {x y : Nat} (h : has p x y) :
    x<p.length ∧ y<p.length ∧ x≠y := by
  obtain ⟨i,hi,ho,ei⟩ := slot h
  have h' : i<p.length := by omega
  have bx : p[i]!<p.length := by simpa [getElem!_pos p i h'] using hp.getElem_lt i h'
  have by' : p[i+1]!<p.length := by simpa [getElem!_pos p (i+1) hi] using hp.getElem_lt (i+1) hi
  have ij := indexUnique hp h' hi
  omega

theorem partnerExists {p : Word} (hp : IsPetalWord p) {z : Nat} (hz : z<p.length) (hn : z≠p[0]!) :
    ∃ y, has p z y := by
  have mem : z∈p := hp.perm_range.mem_iff.mpr (List.mem_range.mpr hz)
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
  have e : p[i]! = z := by simpa [getElem!_pos p i hi] using eq
  have pos : 0<i := by
    by_cases H : i=0
    · subst i; exact (hn e.symm).elim
    · omega
  have odd := hp.1
  by_cases H : i%2=1
  · refine ⟨p[i+1]!,Or.inl ((pairsAtZero_indices _ _).mpr ⟨i,by omega,H,?_⟩)⟩
    rw [e]
  · refine ⟨p[i-1]!,Or.inr ((pairsAtZero_indices _ _).mpr ⟨i-1,by omega,by omega,?_⟩)⟩
    rw [show i-1+1=i by omega,e]


theorem apart {p : Word} (hp : IsPetalWord p) {z y a b : Nat} (h : has p z y)
    (ab : has p a b) (hz : z≠a ∧ z≠b) : y≠a ∧ y≠b := by
  constructor
  · rintro rfl; exact hz.2 (partnerUnique hp (Or.symm h) ab)
  · rintro rfl; exact hz.1 (partnerUnique hp (Or.symm h) (Or.symm ab))

def based (k j : Nat) (rev : Bool) (s : Nat) :=
  rotPos (loc k j rev s) (tPlusAt (linearWord (2*k)) j 0 rev)

theorem basedFacts {k j s : Nat} (hj : j≤4*k+1) (hs : s<4*k+3) (rev : Bool) :
    IsPetalWord (based k j rev s) ∧ (based k j rev s).length=4*k+3 ∧ (based k j rev s)[0]! = s := by
  let p := tPlusAt (linearWord (2*k)) j 0 rev
  have hj' : j≤(linearWord (2*k)).length := by simp; omega
  have hp : IsPetalWord p := (linearWord_isPetalWord _).tPlusAt j 0 hj' (by omega) rev
  have hl : p.length=4*k+3 := by dsimp [p]; rw [tPlusAt_length _ _ _ _ hj',linearWord_length]; omega
  change IsPetalWord (rotPos _ p) ∧ (rotPos _ p).length=_ ∧ (rotPos _ p)[0]! = s
  refine ⟨hp.rotPos _,by simpa only [rotPos_length] using hl,?_⟩
  obtain ⟨hh,he⟩ := List.getElem?_eq_some_iff.mp (atLoc hj hs rev)
  change loc k j rev s<p.length at hh
  have hz : 0<(rotPos (loc k j rev s) p).length := by simp [hl]
  rw [getElem!_pos (rotPos _ p) 0 hz,rotPos_getElem hp.2.1]
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt hh] using he

/-- A singleton open height interval must be occupied by the unmatched height. -/
theorem forced {k j s a b c d z r m w : Nat} {rev : Bool} (hj : j≤4*k+1) (hs : s<4*k+3)
    (hr : r<4*k+3) (hm : m+2≤w) (hz : z<4*k+3)
    (ab : member k j rev s a b) (cd : member k j rev s c d)
    (dist : Distinguished (4*k+3) r m w (a,b) (c,d)) (other : z≠a ∧ z≠b ∧ z≠c ∧ z≠d)
    (sep : ∀ y, y<4*k+3 → away z y (a,b) (c,d) → divides (a,b) (c,d) z y)
    (good : ∀ x y, member k j rev s x y → validOtherPair m w (spin (4*k+3) r x) (spin (4*k+3) r y)=true) :
    s=z := by
  let p := based k j rev s
  obtain ⟨hp,hl,head⟩ := basedFacts hj hs rev
  change has p a b at ab
  change has p c d at cd
  by_cases H : s=z
  · exact H
  · obtain ⟨y,hy⟩ := partnerExists hp (z:=z) (by omega) (by omega)
    have wb := pairBounds hp hy
    have eb := pairBounds hp ab
    have fb := pairBounds hp cd
    have w1 := apart hp hy ab ⟨other.1,other.2.1⟩
    have w2 := apart hp hy cd other.2.2
    have sep' := sep y (by omega) ⟨Ne.symm wb.2.2,w1.1,w1.2,w2⟩
    have bad := singletonBlocked hr hm (e:=(a,b)) (f:=(c,d))
      ⟨by dsimp; omega,by dsimp; omega⟩ ⟨by dsimp; omega,by dsimp; omega⟩ hz (by omega) dist sep'
    have G := good _ _ hy
    rw [bad] at G
    contradiction

theorem sortedImpossible {k j s a b c d r m w : Nat} {rev : Bool}
    (hk : 2≤k) (hj : j≤4*k+1) (hs : s<4*k+3)
    (hr : r<4*k+3) (hm : m+2≤w) (_hw : w+1<4*k+3)
    (hab : a<b) (hcd : c<d) (hac : a<c) (dis : b≠c ∧ b≠d)
    (ab : member k j rev s a b) (cd : member k j rev s c d)
    (dist : Distinguished (4*k+3) r m w (a,b) (c,d))
    (good : ∀ x y, member k j rev s x y → validOtherPair m w (spin (4*k+3) r x) (spin (4*k+3) r y)=true) : False := by
  obtain ⟨hp,hl,hh⟩ := basedFacts hj hs rev
  have E := pairBounds hp (show has (based k j rev s) a b from ab)
  have F := pairBounds hp (show has (based k j rev s) c d from cd)
  have cand := distinguished_candidate hr (e:=(a,b)) (f:=(c,d))
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) dist
  have neig (x y : Nat) (h : member k j rev s x y) :
      neighbor (4*k+3) (loc k j rev x) (loc k j rev y) := by
    have bb := pairBounds hp (show has (based k j rev s) x y from h)
    have H := ofMember hj hs (by omega) (by omega) h
    exact H.elim (fun t => Or.inl t.1) (fun t => Or.inr t.1)
  have P := allCandidates hk hj (by omega) (by omega) hab hcd hac dis (neig _ _ ab) (neig _ _ cd) cand
  obtain ⟨f1,f2,f3,f4⟩ := normalizedFour k j hk hj rev
  rcases P with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have H := forced hj hs hr hm (z:=1) (by omega) ab cd dist (by omega) (by
      intro y hy h; simp only [away, divides, Separates, Circular] at h ⊢; omega) good
    subst s
    exact f1 ⟨ab,(Or.symm cd)⟩
  · have H := forced hj hs hr hm (z:=(4*k+3-2)) (by omega) ab cd dist (by omega) (by
      intro y hy h; simp only [away, divides, Separates, Circular] at h ⊢; omega) good
    subst s
    exact f2 ⟨ab,cd⟩
  · have H := forced hj hs hr hm (z:=3) (by omega) ab cd dist (by omega) (by
      intro y hy h; simp only [away, divides, Separates, Circular] at h ⊢; omega) good
    subst s
    exact f3 ⟨ab,cd⟩
  · have H := forced hj hs hr hm (z:=0) (by omega) ab cd dist (by omega) (by
      intro y hy h; simp only [away, divides, Separates, Circular] at h ⊢; omega) good
    subst s
    exact f4 ⟨ab,(Or.symm cd)⟩
theorem pairFlip (a b c d : Nat) : samePair a b c d = samePair b a c d := by
  unfold samePair
  rw [Bool.and_comm (b==c),Bool.and_comm (b==d),Bool.or_comm]
theorem validFlip (m w a b : Nat) : validOtherPair m w a b = validOtherPair m w b a := by
  unfold validOtherPair
  rw [pairFlip a b m (w+1),pairFlip a b (m+1) w]
  congr 1
  exact BEq.comm
theorem flipD {M r m w a b c d : Nat} (h : Distinguished M r m w (a,b) (c,d)) :
    Distinguished M r m w (b,a) (c,d) := by
  unfold Distinguished at *
  simp only at *
  simpa only [pairFlip (spin M r b) (spin M r a)] using h

theorem unorderedImpossible {k j s a b c d r m w : Nat} {rev : Bool}
    (hk : 2≤k) (hj : j≤4*k+1) (hs : s<4*k+3)
    (hr : r<4*k+3) (hm : m+2≤w) (hw : w+1<4*k+3)
    (ab : member k j rev s a b) (cd : member k j rev s c d)
    (dist : Distinguished (4*k+3) r m w (a,b) (c,d))
    (good : ∀ x y, member k j rev s x y → validOtherPair m w (spin (4*k+3) r x) (spin (4*k+3) r y)=true) : False := by
  have D : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by
    simp only [Distinguished,samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at dist
    rcases dist with ⟨O,I⟩|⟨O,I⟩ <;> rcases O with O|O <;> rcases I with I|I
    all_goals repeat' apply And.intro
    all_goals rintro rfl <;> omega
  have AB : member k j rev s b a := Or.symm ab
  have CD : member k j rev s d c := Or.symm cd
  have d10 := flipD dist
  have t1 : Distinguished (4*k+3) r m w (c,d) (a,b) := Or.symm dist
  have d01 : Distinguished (4*k+3) r m w (a,b) (d,c) := Or.symm (flipD t1)
  have d11 := flipD d01
  by_cases a1 : a<b <;> by_cases c1 : c<d
  · by_cases H : a<c
    · exact sortedImpossible hk hj hs hr hm hw (by omega) (by omega) H (by omega) ab cd dist good
    · exact sortedImpossible hk hj hs hr hm hw (by omega) (by omega) (by omega) (by omega) cd ab (Or.symm dist) good
  · by_cases H : a<d
    · exact sortedImpossible hk hj hs hr hm hw (by omega) (by omega) H (by omega) ab CD d01 good
    · exact sortedImpossible hk hj hs hr hm hw (by omega) (by omega) (by omega) (by omega) CD ab (Or.symm d01) good
  · by_cases H : b<c
    · exact sortedImpossible hk hj hs hr hm hw (by omega) (by omega) H (by omega) AB cd d10 good
    · exact sortedImpossible hk hj hs hr hm hw (by omega) (by omega) (by omega) (by omega) cd AB (Or.symm d10) good
  · by_cases H : b<d
    · exact sortedImpossible hk hj hs hr hm hw (by omega) (by omega) H (by omega) AB CD d11 good
    · exact sortedImpossible hk hj hs hr hm hw (by omega) (by omega) (by omega) (by omega) CD AB (Or.symm d11) good
theorem mapPairs (p : Word) (f : Nat → Nat) :
    pairsAdj (p.map f) = (pairsAdj p).map (fun e => (f e.1,f e.2)) := by
  match p with
  | [] | [_] => rfl
  | x :: y :: t => simp only [List.map_cons,pairsAdj,mapPairs t]
theorem mapZero (p : Word) (f : Nat → Nat) :
    pairsAtZero (p.map f) = (pairsAtZero p).map (fun e => (f e.1,f e.2)) := by
  cases p with
  | nil => rfl
  | cons x t => exact mapPairs t f

theorem basedNoExchange {k j s r : Nat} {rev : Bool} (hk : 2≤k) (hj : j≤4*k+1)
    (hs : s<4*k+3) (hr : r<4*k+3) (q : Word) :
    ¬ XMoveAtZero ((based k j rev s).map (spin (4*k+3) r)) q := by
  let p := based k j rev s
  let F := spin (4*k+3) r
  rintro ⟨_,_,m,w,hm,hw,⟨e,he,eo⟩,⟨f,hf,fi⟩,all,_⟩
  have hl := (basedFacts hj hs rev).2.1
  have hw' : w+1<4*k+3 := by simpa [hl] using hw
  rw [mapZero] at he hf all
  obtain ⟨⟨a,b⟩,E,rfl⟩ := List.mem_map.mp he
  obtain ⟨⟨c,d⟩,G,rfl⟩ := List.mem_map.mp hf
  apply unorderedImpossible hk hj hs hr hm hw' (a:=a) (b:=b) (c:=c) (d:=d) (rev:=rev)
    (Or.inl E) (Or.inl G) (Or.inl ⟨eo,fi⟩)
  intro x y xy
  rcases xy with xy|xy
  · exact all (F x,F y) (List.mem_map.mpr ⟨(x,y),xy,rfl⟩)
  · rw [validFlip]
    exact all (F y,F x) (List.mem_map.mpr ⟨(y,x),xy,rfl⟩)
theorem heightShiftLinear (n t : Nat) (ht : t<2*n+1) :
    ∃ d, (linearWord n).map (fun x => (x+t)%(2*n+1)) = rotPos d (linearWord n) := by
  let d := if t%2=0 then t/2 else (t+(2*n+1))/2
  have hd : 2*d=t ∨ 2*d=t+(2*n+1) := by dsimp [d]; split <;> omega
  refine ⟨d,?_⟩
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map,linearWord_getElem,rotPos_linearWord_getElem, Nat.mod_add_mod,
      Nat.mul_add]
    rcases hd with e|e
    · rw [e]
    · rw [e,←Nat.add_assoc,Nat.add_mod_right]

/-- Normalize any insertion height cut to zero, up to a rotation of heights
and a cyclic change of starting position. -/
theorem normalizeInsertion (n j m : Nat) (hj : j≤2*n+1) (hm : m≤2*n+1) (rev : Bool) :
    ∃ r<2*n+3, ∃ j'<2*n+1,
      CyclicEq ((tPlusAt (linearWord n) j m rev).map (fun x => (x+r)%(2*n+3)))
        (tPlusAt (linearWord n) j' 0 rev) := by
  let N := 2*n+1
  have hN : (linearWord n).length=N := linearWord_length _
  have bound : ∀ {x}, x∈linearWord n → x < (linearWord n).length := fun hx => (linearWord_isPetalWord n).mem_lt hx
  by_cases zero : m=0
  · subst m
    refine ⟨0,by omega,?_⟩
    have hp := (linearWord_isPetalWord n).tPlusAt j 0 (by omega) (by omega) rev
    have hl := tPlusAt_length (linearWord n) j 0 rev (by omega)
    have he : (tPlusAt (linearWord n) j 0 rev).map (fun x => (x+0)%(2*n+3)) =
        tPlusAt (linearWord n) j 0 rev := by
      apply Eq.trans (b := (tPlusAt (linearWord n) j 0 rev).map id) _ (List.map_id _)
      apply List.map_congr_left
      intro x hx
      have := hp.mem_lt hx
      simp only [Nat.add_zero,id_eq]
      apply Nat.mod_eq_of_lt
      omega
    rw [he]
    obtain ⟨j',hj',h'⟩ := tPlusAt_rotPos_cyclicEq_gen (linearWord n) (by omega) 0 j 0 (by omega) rev
    rw [rotPos_zero] at h'
    exact ⟨j',by omega,h'⟩
  · let r := N+2-m
    have hr : r<N+2 := by dsimp [r]; omega
    have hr' : N+2≤m+r := by dsimp [r]; omega
    have h := (tPlusAt_rotHeight_gen (linearWord n) N hN (fun x hx => by simpa [hN] using bound hx) j m r (by omega) (by omega) rev).2 hr' hr
    have hm' : m+r-(N+2)=0 := by dsimp [r]; omega
    rw [hm'] at h
    have ht : r-2<2*n+1 := by dsimp [r,N]; omega
    obtain ⟨d,hd⟩ := heightShiftLinear n (r-2) ht
    change (linearWord n).map (fun x => (x+(r-2))%N) = _ at hd
    rw [hd] at h
    obtain ⟨j',hj',h'⟩ := tPlusAt_rotPos_cyclicEq_gen (linearWord n) (by omega) d j 0 (by omega) rev
    refine ⟨r,by omega,j',by omega,?_⟩
    change CyclicEq ((tPlusAt (linearWord n) j m rev).map (fun x => (x+r)%(N+2))) _
    rw [h.2]
    exact h'
theorem baseChoice {k j : Nat} (hj : j≤4*k+1) (rev : Bool) (d : Nat) :
    ∃ s<4*k+3, rotPos d (tPlusAt (linearWord (2*k)) j 0 rev)=based k j rev s := by
  let p := tPlusAt (linearWord (2*k)) j 0 rev
  have hj' : j≤(linearWord (2*k)).length := by simp; omega
  have hp : IsPetalWord p := (linearWord_isPetalWord _).tPlusAt j 0 hj' (by omega) rev
  have hl : p.length=4*k+3 := by dsimp [p]; rw [tPlusAt_length _ _ _ _ hj',linearWord_length]; omega
  have hd := Nat.mod_lt d (by omega : 0<p.length)
  let s := p[d%p.length]'hd
  have hs : s<4*k+3 := by simpa [s,hl] using hp.getElem_lt (d%p.length) hd
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (atLoc hj hs rev)
  change p[loc k j rev s]'hi = p[d%p.length] at he
  have h' := congrArg (fun x => p.idxOf x) he
  simp only [hp.nodup.idxOf_getElem] at h'
  exact ⟨s,hs,by change rotPos d p = rotPos _ p; rw [h',rotPos_mod]⟩

theorem commuteMap (p : Word) (d : Nat) (f : Nat → Nat) :
    (rotPos d p).map f = rotPos d (p.map f) := by
  simp [rotPos]; split <;> simp

theorem rawNoExchange {k j m : Nat} (hk : 2≤k) (hj : j≤4*k+1) (hm : m≤4*k+1)
    (rev : Bool) (s : Nat) (q : Word) :
    ¬XMoveAtZero (rotPos s (tPlusAt (linearWord (2*k)) j m rev)) q := by
  let N := 4*k+1
  let M := 4*k+3
  let p := tPlusAt (linearWord (2*k)) j m rev
  have hj' : j≤(linearWord (2*k)).length := by simp; omega
  have hl : p.length=M := by dsimp [p,M]; rw [tPlusAt_length _ _ _ _ hj',linearWord_length]; omega
  have hp : IsPetalWord p := (linearWord_isPetalWord _).tPlusAt j m hj' (by simp; omega) rev
  have norm := normalizeInsertion (2*k) j m (by omega) (by omega) rev
  rw [show 2*(2*k)+1=N by dsimp [N]; omega,show 2*(2*k)+3=M by dsimp [M]; omega] at norm
  obtain ⟨r,hr,j',hj',cc⟩ := norm
  obtain ⟨d,hd⟩ := cyclicEq_symm cc
  let t := if r=0 then 0 else M-r
  have ht : t<M := by dsimp [t]; split <;> omega
  have inv (x : Nat) (hx : x<M) : spin M t ((x+r)%M) = x := by
    rw [singleWrap (by omega : x+r<2*M)]
    simp only [spin,t]
    repeat' first | (solve | omega) | split
  let F := fun x : Nat => (x+r)%M
  let G := spin M t
  have mapped : (rotPos s p).map F = rotPos (s+d) (tPlusAt (linearWord (2*k)) j' 0 rev) := by
    rw [commuteMap, ← rotPos_add, hd]
  obtain ⟨sh,hh,H⟩ := baseChoice (k:=k) (j:=j') (by omega) rev (s+d)
  rw [H] at mapped
  have H' := congrArg (List.map G) mapped
  rw [List.map_map] at H'
  have U : (rotPos s p).map (G ∘ F) = rotPos s p := by
    apply Eq.trans (b:=(rotPos s p).map id) _ (List.map_id _)
    apply List.map_congr_left
    intro x hx
    have bx := (hp.rotPos s).mem_lt hx
    exact inv x (by simpa only [rotPos_length,hl] using bx)
  rw [U] at H'
  change ¬XMoveAtZero (rotPos s p) q
  rw [H']
  exact basedNoExchange hk (by omega) hh ht q
theorem boolNoX {p : Word} (h : ∀ q, ¬XMoveAtZero p q) : hasXMoveAtZeroB p=false := by
  cases hb : hasXMoveAtZeroB p with
  | false => rfl
  | true =>
    exfalso
    unfold hasXMoveAtZeroB at hb
    split at hb
    · contradiction
    · rename_i hc
      have bounds : p.length%2=1 ∧ 5≤p.length := by
        simp at hc
        omega
      obtain ⟨e,he,hh⟩ := List.any_eq_true.mp hb
      dsimp only at hh
      split at hh
      · contradiction
      · let m := min e.1 e.2
        let w := max e.1 e.2-1
        change isValidXMW _ _ m w = true at hh
        simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true] at hh
        exact h (p.map (swapMW m w)) ⟨bounds.1,bounds.2,m,w,hh.1.1.1.1,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2,rfl⟩

theorem boolNoDel {p : Word} (h : ∀ q, ¬TMinusAtHead p q) : hasTMinusHeadB p=false := by
  cases p with
  | nil => rfl
  | cons a p =>
    cases p with
    | nil => rfl
    | cons b rest =>
      simp only [hasTMinusHeadB,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
      have H : ¬(a+1=b ∨ b+1=a) := fun eq =>
        h _ ⟨a,b,rest,rfl,eq,rfl⟩
      omega

theorem firstDescentFour {k : Nat} (hk : 2≤k) (q : Word) (hq : q.length<4*k+1) :
    ¬ReachableBounded (4*k+3) (linearWord (2*k)) q := by
  let p := linearWord (2*k)
  let N := 4*k+1
  have hl : p.length=N := by dsimp [p,N]; simp; omega
  apply super_rigid_locks_auto N (by dsimp [N]; omega) (by dsimp [N]; omega) [p]
  · intro u hu
    rw [List.mem_singleton] at hu; subst u
    exact ⟨linearWord_isPetalWord _,hl⟩
  · intro u hu
    rw [List.mem_singleton] at hu; subst u
    exact ⟨p,by simp,cyclicEq_symm ⟨1,rfl⟩⟩
  · intro u hu
    rw [List.mem_singleton] at hu; subst u
    exact ⟨p,by simp,cyclicEq_symm ⟨_,(rotHeight_linearWord _).symm⟩⟩
  · intro u hu
    rw [List.mem_singleton] at hu; subst u
    exact ⟨p,by simp,cyclicEq_symm ⟨_,(symWord_linearWord _).symm⟩⟩
  · intro u hu d hd
    rw [List.mem_singleton] at hu; subst u
    exact boolNoDel (fun v => linearWord_no_TMinus _ (by omega) d)
  · intro u hu d hd
    rw [List.mem_singleton] at hu; subst u
    exact boolNoX (fun v => linearWord_no_XMove _ (by omega) d)
  · intro u hu j hj m hm rev s _
    rw [List.mem_singleton] at hu; subst u
    exact boolNoX (rawNoExchange hk (by omega) hm rev s)
  · exact List.mem_singleton.mpr rfl
  · exact hq

#print axioms firstDescentFour

/-- A path of petal words under an even cap already fits under the preceding odd cap. -/
private theorem drop_even_cap {B : Nat} {p q : Word} (hodd : B % 2 = 1) (hp : IsPetalWord p)
    (h : ReachableBounded (B + 1) p q) : ReachableBounded B p q := by
  induction h with
  | refl p hle => exact .refl p (by have := hp.1; omega)
  | step p r q hle hm _ ih =>
    exact .step p r q (by have := hp.1; omega) hm (ih (hm.preserves_isPetalWord hp))


theorem firstDescentPeak {k B : Nat} (hk : 2≤k) {q : Word} (hq : q.length<4*k+1)
    (path : ReachableBounded B (linearWord (2*k)) q) : 4*k+5≤B := by
  by_cases large : 4*k+5≤B
  · exact large
  · have H : ReachableBounded ((4*k+3)+1) (linearWord (2*k)) q := path.mono (by omega)
    exact (firstDescentFour hk q hq (drop_even_cap (by omega : (4*k+3)%2=1) (linearWord_isPetalWord _) H)).elim
#print axioms firstDescentPeak
end Referee

/-! Coordinate lemmas for the rectangular disk replacements and the displaced
projection. The ordered-coordinate lemmas use the complementary-arc support
descriptions in the paper proof. The last section models the projected
vertical spans and the two outer arms. -/
namespace RefereeGeometry
def col (n j : Nat) := if j%2=0 then j/2 else n+1+j/2
theorem columns {n i j : Nat} (hi : i≤2*n) (hj : j≤2*n) :
    col n i = col n j ↔ i=j := by
  unfold col
  split <;> split <;> omega

theorem colFormula {n j : Nat} (hj : j≤2*n) :
    (j*(n+1))%(2*n+1) = col n j := by
  generalize ht : j/2 = t
  by_cases h : j%2=0
  · have he : j=2*t := by omega
    have eq : j*(n+1)=(2*n+1)*t+t := by
      rw [he]; simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm] <;> omega
    rw [eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [col,h,ht]
  · have he : j=2*t+1 := by omega
    have eq : j*(n+1)=(2*n+1)*t+(n+1+t) := by
      rw [he]; simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm] <;> omega
    rw [eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [col,h,ht]

theorem strips {n s y : Nat} (hn : 2≤n) :
    ((s<n ∧ 8*s≤y ∧ y≤8*s+8 ∧ y<4) → s=0) ∧
    ((s<n ∧ 8*s≤y ∧ y≤8*s+8 ∧ 8*n-4<y) → s=n-1) ∧
    ((s+1<n ∧ 8*s+4≤y ∧ y≤8*s+12) → 4≤y ∧ y≤8*n-4) := by omega

theorem specialCols (k : Nat) (hk : 1≤k) :
    (col (2*k) (2*k), col (2*k) (4*k), col (2*k) (2*k-1)) = (k,2*k,3*k) ∧
    (col (2*k+1) (2*k+1), col (2*k+1) (4*k+2), col (2*k+1) (2*k)) = (3*k+2,2*k+1,k) := by
  simp only [Prod.mk.injEq, col]
  repeat' first | constructor | (solve | omega) | split
  all_goals omega

variable {α : Type} [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]

theorem liftClear {x y z o a b l : α} (hx : x=o) (hz : l≤z)
    (rest : z<l ∨ x≠o ∨ (z≤l ∧ (y=a ∨ y=b)) ∨ o<x) :
    (x,y,z)=(o,a,l) ∨ (x,y,z)=(o,b,l) := by
  simp only [Prod.mk.injEq]; grind

theorem shelfClear {x y z o a b h : α} (hz : z=h)
    (rest : z<h ∨ (x=o ∧ (y=a ∨ y=b))) :
    (x,y,z)=(o,a,h) ∨ (x,y,z)=(o,b,h) := by
  simp only [Prod.mk.injEq]; grind

theorem collarClear {x y z o X a b t u h : α} (hlt : a<b) (hz : z=h)
    (outside : (u<a ∧ t=a ∧ u≤y ∧ y≤a) ∨ (b<u ∧ t=b ∧ b≤y ∧ y≤u))
    (rest : z<h ∨ (x=X ∧ a≤y ∧ y≤b) ∨ (x=o ∧ (y=a ∨ y=b)) ∨
      (y=a ∧ t=b) ∨ (y=b ∧ t=a)) :
    (x,y,z)=(o,t,h) ∨ (x,y,z)=(X,t,h) := by
  simp only [Prod.mk.injEq]; grind

theorem floorClear {x y z o X h zero : α} (hx : o≤x ∧ x≤X) (hy : y=zero) (ho : zero<o)
    (rest : (x≤o ∧ z=zero) ∨ x=zero ∨ (x=X ∧ z=h) ∨ zero<y) :
    (x,y,z)=(o,zero,zero) ∨ (x,y,z)=(X,zero,h) := by
  simp only [Prod.mk.injEq]; grind

theorem ceilingClear {x y z c X T lo hi : α} (hx : x≤c) (hy : y=T) (hc : c<X)
    (rest : (x=c ∧ z=lo) ∨ (c≤x ∧ z=hi) ∨ x=X ∨ y<T) :
    (x,y,z)=(c,T,lo) ∨ (x,y,z)=(c,T,hi) := by
  simp only [Prod.mk.injEq]; grind
omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] in
theorem cornerClear {ι κ : Type} {column : ι → α} {row : κ → α}
    (vc : ∀ i j, column i=column j → i=j) (hr : ∀ m n, row m=row n → m=n)
    {i iv : ι} {m mh : κ} {x y : α} (v : column iv=x) (h : row mh=y) :
    (column i=x → i=iv) ∧ (row m=y → m=mh) := by
  exact ⟨fun hi => vc _ _ (hi.trans v.symm), fun hm => hr _ _ (hm.trans h.symm)⟩

theorem stripEnds {n s : Nat} (hn : 2≤n) :
  (s<n → (2*s<1 ↔ s=0) ∧ (2*n-1<2*s+2 ↔ s=n-1)) ∧
  (s+1<n → 1≤2*s+1 ∧ 2*s+3≤2*n-1) := by omega

theorem levels {N : Nat} (hN : 5≤N) :
    0<3 ∧ 3<4 ∧ 4<4*(N-2) ∧
    4*(N-2)<4*N-7 ∧ 4*N-7<4*(N-1) ∧ N-1<N+1 ∧ N+1<N+2 := by omega


theorem armPositions (k : Nat) (hk : 1≤k) :
    (0<k ∧ 2*k<3*k ∧ 3*k<4*k+2 ∧ 4*k+2<4*k+3) ∧
    (0<3*k+2 ∧ k<2*k+1 ∧ 2*k+1<3*k+2 ∧ 3*k+2<4*k+4 ∧ 4*k+4<4*k+5) := by omega

/-- Index 0,...,2n denotes an old column. The two remaining indices
denote the outer returns. Height coordinates in the projection are scaled by four. -/
def finalColumn (n j : Nat) := if j≤2*n then col n j else j+1
def finalRow (n j : Nat) :=
  if j≤2*n then 4*j else if j=2*n+1 then 3 else 8*n-3
def verticalSpan (n j : Nat) : Nat × Nat :=
  if j<n then (8*j,8*j+8)
  else if j=n then (3,4)
  else if j<2*n then (8*(j-(n+1))+4,8*(j-(n+1))+12)
  else if j=2*n then (8*n-4,8*n-3)
  else if j=2*n+1 then (3,8*n)
  else (0,8*n-3)

theorem columnBound {n j : Nat} (hj : j≤2*n) : col n j≤2*n := by
  unfold col; split <;> omega

theorem finalLines {n i j : Nat} (hn : 2≤n) (hi : i≤2*n+2) (hj : j≤2*n+2) :
    (finalColumn n i=finalColumn n j ↔ i=j) ∧ (finalRow n i=finalRow n j ↔ i=j) := by
  constructor
  · unfold finalColumn
    split <;> rename_i h
    · have := columnBound h
      split <;> rename_i h'
      · exact columns h h'
      · omega
    · split <;> rename_i h'
      · have := columnBound h'; omega
      · omega
  · unfold finalRow
    repeat' first | (solve | omega) | split
    all_goals omega

theorem straightJoinClear {n j : Nat} (hn : 2≤n) (hj : j≤2*n+2)
    (hx : finalColumn n j = col n n) :
    ¬ ((verticalSpan n j).1≤8*n ∧ 8*n≤(verticalSpan n j).2) := by
  have he : finalColumn n n = col n n := by simp [finalColumn,show n≤2*n by omega]
  rw [←he] at hx
  have h := (finalLines hn hj (j:=n) (by omega)).1.mp hx
  subst j
  simp [verticalSpan]; omega

theorem interiorAtLower {n j : Nat} (hn : 2≤n) (hj : j≤2*n+2) :
    (verticalSpan n j).1<3 ∧ 3<(verticalSpan n j).2 ↔ j=0 ∨ j=2*n+2 := by
  unfold verticalSpan
  repeat' first | (solve | omega) | split
  all_goals omega

theorem interiorAtUpper {n j : Nat} (hn : 2≤n) (_hj : j≤2*n+2) :
    (verticalSpan n j).1<8*n-3 ∧ 8*n-3<(verticalSpan n j).2 ↔ j=n-1 ∨ j=2*n+1 := by
  unfold verticalSpan
  repeat' first | (solve | omega) | split
  all_goals omega

def armCross (n j row left right : Nat) : Prop :=
  left<finalColumn n j ∧ finalColumn n j<right ∧
  (verticalSpan n j).1<row ∧ row<(verticalSpan n j).2

theorem lowerArm {n j : Nat} (hn : 2≤n) (hj : j≤2*n+2) :
    ¬armCross n j 3 (col n n) (2*n+2) := by
  rintro ⟨left,right,span⟩
  rcases (interiorAtLower hn hj).mp span with rfl|rfl
  · simp [finalColumn,col] at left
  · simp [finalColumn,show ¬2*n+2≤2*n by omega] at right

theorem upperArm {n j : Nat} (hn : 2≤n) (hj : j≤2*n+2) :
    armCross n j (8*n-3) (col n (2*n)) (2*n+3) ↔
      (j=n-1 ∧ col n (2*n)<col n (n-1)) ∨ j=2*n+1 := by
  have leftBound := columnBound (n:=n) (j:=2*n) (by omega)
  have lastBound := columnBound (n:=n) (j:=n-1) (by omega)
  have outer : finalColumn n (2*n+1)=2*n+2 := by simp [finalColumn,show ¬2*n+1≤2*n by omega]
  have last : finalColumn n (n-1)=col n (n-1) := by simp [finalColumn,show n-1≤2*n by omega]
  unfold armCross
  rw [interiorAtUpper hn hj]
  constructor
  · rintro ⟨h,_,h'|h'⟩
    · subst j; exact Or.inl ⟨rfl,by simpa only [last] using h⟩
    · exact Or.inr h'
  · rintro (⟨rfl,h⟩|rfl)
    · rw [last]; omega
    · rw [outer]; omega

/-- At an ordinary corner, vertical and horizontal support labels are determined by its coordinates. -/
theorem regularCorner {n i j a b : Nat} (hn : 2≤n)
    (hi : i≤2*n+2) (hj : j≤2*n+2) (ha : a≤2*n+2) (hb : b≤2*n+2) :
    finalColumn n i=finalColumn n j ∧ finalRow n a=finalRow n b ↔ i=j ∧ a=b := by
  rw [(finalLines hn hi hj).1,(finalLines hn ha hb).2]

end RefereeGeometry
#print axioms RefereeGeometry.collarClear
#print axioms RefereeGeometry.straightJoinClear
#print axioms RefereeGeometry.upperArm
