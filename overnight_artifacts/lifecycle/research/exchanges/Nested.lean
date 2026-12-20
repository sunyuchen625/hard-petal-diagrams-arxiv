import ChordInsertion

/-! The common-basepoint criterion. All definitions of words, edgeTest,
CyclicEq, clear and XMoveAtZero are imported from the main development.
The ordinary height cut is arbitrary. Neither traversal edge is oriented
by height. The two intervening lists are allowed to be empty. -/

namespace HardPetal.Chords.Nested

/-- Number of odd-length runs of one specified colour. -/
def count (m : Nat → Bool) (c : Bool) : Word → Nat
  | [] => 0
  | [x] => if m x = c then 1 else 0
  | x::y::t =>
    if m x = m y then count m c t
    else (if m x = c then 1 else 0) + count m c (y::t)

theorem both (m : Nat → Bool) (u : Word) :
    count m true u + count m false u = oddRuns m u := by
  match u with
  | [] => rfl
  | [x] => cases h : m x <;> simp [count, oddRuns, h]
  | x::y::t =>
    rw [count, count, oddRuns]
    split
    · exact both m t
    · have h := both m (y::t)
      cases e : m x <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        ite_false, ite_true] <;> omega

theorem same {m f : Nat → Bool} (c : Bool) (u : Word)
    (eq : ∀ x ∈ u, m x = f x) : count m c u = count f c u := by
  match u with
  | [] => rfl
  | [x] => simp [count,eq x (by simp)]
  | x::y::t =>
    rw [count, count, eq x (by simp), eq y (by simp)]
    rw [same c t (by intro z hz; exact eq _ (by simp [hz])) (f := f),
        same c (y::t) (by intro z hz; exact eq _ (by simp [hz])) (f := f)]

theorem skip_other (m : Nat → Bool) (c : Bool) (x : Nat) (u : Word)
    (hx : m x ≠ c) : count m c (x::u) = count m c u := by
  match u with
  | [] => simp [count,hx]
  | b::t =>
    rw [count]
    split
    · rename_i h
      exact (skip_other m c b t (by rw [← h]; exact hx)).symm
    · simp

/-- A two-element block of the other colour separates all c-runs. -/
theorem barrier (m : Nat → Bool) (c : Bool) (u v : Word) (x y : Nat)
    (hx : m x ≠ c) (hy : m y = m x) :
    count m c (u ++ x::y::v) = count m c u + count m c v := by
  match u with
  | [] => simp [count,hy]
  | [a] =>
    by_cases h : m a = m x
    · rw [List.singleton_append, count.eq_3, ite_eq_left h, skip_other m c y v (by rw [hy]; exact hx)]
      simp [count,h,hx]
    · rw [List.singleton_append, count.eq_3, ite_eq_right h, skip_other m c x _ hx,
        skip_other m c y _ (by rw [hy]; exact hx), count]
  | a::b::t =>
    rw [List.cons_append, List.cons_append, count, count]
    split
    · exact barrier m c t v x y hx hy
    · rw [Nat.add_assoc]
      exact congrArg (_ + ·) (barrier m c (b::t) v x y hx hy)

theorem parity (m : Nat → Bool) (u : Word) :
    oddRuns m u % 2 = u.length % 2 := by
  match u with
  | [] | [_] => rfl
  | a::b::t =>
    rw [oddRuns]
    split
    · have h := parity m t
      simp only [List.length_cons]
      omega
    · have h := parity m (b::t)
      rw [List.length_cons]
      omega

/-- Each individual test sees all odd runs of the colour opposite its
inserted two-letter block. The two tests therefore bound the total by two.
Parity forces equality with one. -/
theorem separate {m f : Nat → Bool} {a b x y : Nat} (u v : Word)
    (s : ∀ z ∈ u ++ v, m z = f z)
    (x1 : m x = true) (y1 : m y = true) (a0 : f a = false) (b0 : f b = false)
    (test1 : oddRuns m (u++x::y::v) = 1) (test2 : oddRuns f (v++a::b::u) = 1) :
    (complete f u ∧ oneHole f v) ∨ (oneHole f u ∧ complete f v) := by
  have t := both m (u++x::y::v)
  have q := both f (v++a::b::u)
  have su : ∀ z ∈ u, m z = f z := fun z hz => s z (List.mem_append_left _ hz)
  have sv : ∀ z ∈ v, m z = f z := fun z hz => s z (List.mem_append_right _ hz)
  rw [test1, barrier m false u v x y (by simp [x1]) (y1.trans x1.symm),
    same false u su, same false v sv] at t
  rw [test2, barrier f true v u a b (by simp [a0]) (b0.trans a0.symm)] at q
  have total := parity m (u++x::y::v)
  rw [test1] at total
  simp only [List.length_append, List.length_cons] at total
  have bu := both f u
  have bv := both f v
  have pu := parity f u
  have pv := parity f v
  rw [complete_iff, oneHole_iff, oneHole_iff, complete_iff]
  omega

/-- Two directed traversal edges with arbitrary intervening lists. -/
def word (e d : Edge) (u v : Word) : Word :=
  e.1::e.2::(u++d.1::d.2::v)

theorem turn (e d : Edge) (u v : Word) :
    CyclicEq (word e d u v) (word d e v u) := by
  simpa [word] using swapCut (e.1::e.2::u) (d.1::d.2::v)

/-- Base the word inside the odd list. Keep the directions of both edges. -/
theorem atHole {m : Nat → Bool} {e d : Edge} {u v : Word}
    (hu : complete m u) (hv : oneHole m v)
    (he : m e.1 = m e.2) (hd : m d.1 = m d.2) :
    ∃ w, CyclicEq (word e d u v) w ∧ e ∈ pairsAtZero w ∧ d ∈ pairsAtZero w ∧
      ∀ t ∈ pairsAtZero w, m t.1 = m t.2 := by
  obtain ⟨l,z,r,rfl,hl,hr⟩ := hv
  refine ⟨z::(r++e.1::e.2::(u++d.1::d.2::l)),?_,?_⟩
  · simpa [word,List.append_assoc] using
      swapCut (e.1::e.2::(u++d.1::d.2::l)) (z::r)
  simp only [pairsAtZero, pairsAdj_append_even r _ hr.1, pairsAdj,
    pairsAdj_append_even u _ hu.1, List.mem_append, List.mem_cons]
  refine ⟨by simp, by simp, ?_⟩
  rintro t (h|rfl|h|rfl|h)
  · exact hr.2 _ h
  · exact he
  · exact hu.2 _ h
  · exact hd
  · exact hl.2 _ h

private theorem head_unique {a : Nat} {u v : Word} (hp : IsPetalWord (a::u))
    (h : CyclicEq (a::u) (a::v)) : u=v := by
  obtain ⟨k,hk⟩ := h
  have hlt : k%(a::u).length < (a::u).length := Nat.mod_lt _ (by simp)
  rw [rotPos,ite_eq_right (by simp)] at hk
  cases h : k%(a::u).length with
  | zero => rw [h] at hk; simpa using hk
  | succ i =>
    rw [h,List.drop_succ_cons] at hk
    cases he : u.drop i with
    | nil =>
      have := List.drop_eq_nil_iff.mp he
      rw [List.length_cons] at hlt h
      omega
    | cons b t =>
      rw [he,List.cons_append] at hk
      have e := (List.cons.inj hk).1
      exact ((List.nodup_cons.mp hp.nodup).1
        (List.mem_of_mem_drop (i := i) (by simp [he, e]))).elim

private theorem splitPair {e : Edge} (l : Word) (h : e ∈ pairsAdj l) :
    ∃ u v, l = u ++ e.1::e.2::v ∧ u.length%2 = 0 := by
  match l with
  | [] | [_] => simp [pairsAdj] at h
  | a::b::t =>
    rw [pairsAdj,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨[],t,rfl,rfl⟩
    obtain ⟨u,v,rfl,hu⟩ := splitPair t h
    exact ⟨a::b::u,v,rfl,by simp; omega⟩

theorem test_of_clear {e : Edge} {l w : Word}
    (hp : IsPetalWord (e.1::e.2::l))
    (hc : CyclicEq (e.1::e.2::l) w) (h : clear (pairsAtZero w) e) :
    edgeTest (e.1::e.2::l)=1 := by
  cases w with
  | nil => simp [clear,pairsAtZero] at h
  | cons z t =>
    obtain ⟨u,v,rfl,hu⟩ := splitPair t h.1
    have turn' : CyclicEq (z::(u++e.1::e.2::v)) (e.1::e.2::(v++z::u)) := by
      simpa using swapCut (z::u) (e.1::e.2::v)
    have eq : l=v++z::u := (List.cons.inj
        (head_unique hp (cyclicEq_trans hc turn'))).2
    have ho := hp.1
    rw [eq] at ho ⊢
    simp only [List.length_cons,List.length_append] at ho
    have hall := h.2
    rw [pairsAtZero,pairsAdj_append_even u _ hu,pairsAdj] at hall
    rw [edgeTest,← oneHole_iff]
    exact ⟨v,z,u,rfl,⟨by omega,fun g hg => hall _ (by simp [hg])⟩,
      hu,fun g hg => hall _ (by simp [hg])⟩

private theorem align {e d : Edge} {u v : Word}
    (hp : IsPetalWord (word e d u v)) (ab : Nat) (cd : Nat)
    (hab : ab < cd)
    (ep : samePair e.1 e.2 ab (cd+2)=true)
    (dp : samePair d.1 d.2 (ab+1) (cd+1)=true)
    (t : edgeTest (word e d u v) = 1)
    (s : edgeTest (word d e v u) = 1) :
    ∃ w, CyclicEq (word e d u v) w ∧ e ∈ pairsAtZero w ∧ d ∈ pairsAtZero w ∧
      ∀ z ∈ pairsAtZero w, inside d z := by
  have nd := ((turn e d u v).isPetalWord hp).nodup
  have h₁ := (List.nodup_cons.mp nd).1
  have h₂ := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have eq : ∀ z ∈ u ++ v, side e.1 e.2 z = side d.1 d.2 z := by
    intro z hz
    have hz' : z ∈ v ++ e.1::e.2::u := by
      rcases List.mem_append.mp hz with h|h <;> simp [h]
    have z₁ : z ≠ d.1 := fun h => h₁ (by rw [← h]; simp [hz'])
    have z₂ : z ≠ d.2 := fun h => h₂ (by rw [← h]; exact hz')
    simp only [side,decide_eq_decide,samePair,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq] at ep dp ⊢
    omega
  have marks :
      side e.1 e.2 d.1 = true ∧ side e.1 e.2 d.2 = true ∧
      side d.1 d.2 e.1 = false ∧ side d.1 d.2 e.2 = false := by
    simp only [side,decide_eq_true_iff,decide_eq_false_iff_not,samePair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ep dp ⊢
    omega
  obtain ⟨dx, dy, ex, ey⟩ := marks
  have he := ex.trans ey.symm
  have hd : side d.1 d.2 d.1 = side d.1 d.2 d.2 := inside_self d
  rcases separate u v eq dx dy ex ey t s with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact atHole hu hv he hd
  obtain ⟨w,c,i,j,k⟩ := atHole hv hu hd he
  exact ⟨w,cyclicEq_trans (turn e d u v) c,j,i,k⟩

/-- With an ordinary cut giving outer heights a,b+2 and inner heights
a+1,b+1, the two independent odd-run tests are necessary and sufficient.
The returned common matching contains the original directed edges and
realizes exactly the indicated permutation, without any height move. -/
theorem common_iff {e d : Edge} {u v : Word}
    (hp : IsPetalWord (word e d u v))
    {a b : Nat} (hab : a < b)
    (ep : samePair e.1 e.2 a (b+2)=true)
    (dp : samePair d.1 d.2 (a+1) (b+1)=true) :
    (edgeTest (word e d u v) = 1 ∧ edgeTest (word d e v u) = 1) ↔
      ∃ w, CyclicEq (word e d u v) w ∧
        clear (pairsAtZero w) e ∧ clear (pairsAtZero w) d ∧
        isValidXMW (pairsAtZero w) w.length a (b+1) = true ∧
        XMoveAtZero w (w.map (swapMW a (b+1))) := by
  constructor
  · rintro ⟨t,s⟩
    obtain ⟨w,hc,i,j,k⟩ := align hp a b hab ep dp t s
    have hw := hc.isPetalWord hp
    have bound := pair_bounds hw _ i
    have hb : b+2 < w.length := by
      simp only [samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ep
      omega
    have ok : ∀ z ∈ pairsAtZero w, validOtherPair a (b+1) z.1 z.2 = true := by
      intro z hz
      have hd := k _ hz
      simp only [inside,side,decide_eq_decide,samePair,validOtherPair,Bool.or_eq_true,
        Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hd dp ⊢
      omega
    have outer : clear (pairsAtZero w) e := by
      refine ⟨i,?_⟩
      intro z hz
      by_cases h : d = z
      · subst z
        exact interchange (disjoint_word hw) j i (k _ i)
      have dis := disjoint_word hw _ j _ hz h
      have hd := k _ hz
      simp only [apart,inside,side,decide_eq_decide,samePair,Bool.or_eq_true,
        Bool.and_eq_true,beq_iff_eq] at hd ep dp dis ⊢
      omega
    have ce := cyclicEq_length hc
    have hn : 5 ≤ w.length := by
      have := hp.1
      simp only [word,List.length_cons,List.length_append] at ce this
      omega
    refine ⟨w,hc,outer,⟨j,k⟩,?_,hw.1,hn,a,b+1,by omega,hb,⟨_,i,ep⟩,⟨_,j,dp⟩,ok,rfl⟩
    simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true]
    exact ⟨⟨⟨⟨by omega,hb⟩,_,i,ep⟩,_,j,dp⟩,ok⟩
  · rintro ⟨w,hc,h₁,h₂,_⟩
    have ht := turn e d u v
    exact ⟨test_of_clear hp hc h₁,
      test_of_clear (ht.isPetalWord hp) (cyclicEq_trans (cyclicEq_symm ht) hc) h₂⟩

#print axioms common_iff

private theorem ordered_pair {e : Edge} {l w : Word}
    (hp : IsPetalWord (e.1::e.2::l))
    (hc : CyclicEq (e.1::e.2::l) w)
    {a b : Nat} (hs : samePair e.1 e.2 a b = true)
    (hex : ∃ z ∈ pairsAtZero w, samePair z.1 z.2 a b = true) :
    e ∈ pairsAtZero w := by
  obtain ⟨⟨x,y⟩,hx,hxy⟩ := hex
  have dir : (x,y) = e ∨ (x,y) = (e.2,e.1) := by
    simp only [samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Prod.ext_iff] at hs hxy ⊢
    omega
  rcases dir with h|h
  · exact h ▸ hx
  rw [h] at hx
  cases w with
  | nil => simp [pairsAtZero] at hx
  | cons z t =>
    obtain ⟨u,v,rfl,_⟩ := splitPair _ hx
    have c : CyclicEq (z::(u++e.2::e.1::v)) (e.2::e.1::(v++z::u)) := by
      simpa using swapCut (z::u) (e.2::e.1::v)
    have d : CyclicEq (e.1::e.2::l) (e.2::(l++[e.1])) := by
      simpa using swapCut [e.1] (e.2::l)
    have eq := head_unique (d.isPetalWord hp)
      (cyclicEq_trans (cyclicEq_symm d) (cyclicEq_trans hc c))
    have hn := (List.nodup_cons.mp hp.nodup).1
    cases l with
    | nil => have := hp.1; simp at this
    | cons r l =>
      rw [List.cons_append] at eq
      have hr := (List.cons.inj eq).1
      exact (hn (by simp [hr])).elim

/-- The existing executable exchange test at fixed parameters only needs
to succeed at one cyclic cut. No isolation predicates are assumed on its
side of the equivalence. -/
theorem executable_iff {e d : Edge} {u v : Word}
    (hp : IsPetalWord (word e d u v))
    {a b : Nat} (hab : a < b)
    (ep : samePair e.1 e.2 a (b+2)=true)
    (dp : samePair d.1 d.2 (a+1) (b+1)=true) :
    (edgeTest (word e d u v) = 1 ∧ edgeTest (word d e v u) = 1) ↔
      ∃ w, CyclicEq (word e d u v) w ∧
        isValidXMW (pairsAtZero w) w.length a (b+1) = true := by
  rw [common_iff hp hab ep dp]
  constructor
  · rintro ⟨w,hc,_,_,ok,_⟩
    exact ⟨w,hc,ok⟩
  rintro ⟨w,hc,ok⟩
  have hw := hc.isPetalWord hp
  have ce := cyclicEq_length hc
  have hn : 5 ≤ w.length := by
    have := hp.1
    simp only [word,List.length_cons,List.length_append] at ce this
    omega
  have cf := ok
  simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true] at cf
  obtain ⟨⟨⟨⟨hm,hn'⟩,oe⟩,od⟩,all⟩ := cf
  have i := ordered_pair (e:=e) hp hc ep oe
  have rot := turn e d u v
  have j := ordered_pair (e:=d) (rot.isPetalWord hp)
    (cyclicEq_trans (cyclicEq_symm rot) hc) dp od
  have inner : clear (pairsAtZero w) d := by
    refine ⟨j,?_⟩
    intro z hz
    have v' := all _ hz
    simp only [validOtherPair,inside,side,samePair,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,decide_eq_decide,decide_eq_true_eq] at v' dp ⊢
    omega
  have outer : clear (pairsAtZero w) e := by
    refine ⟨i,?_⟩
    intro z hz
    by_cases h : d=z
    · subst z; exact interchange (disjoint_word hw) j i (inner.2 _ i)
    have dis := disjoint_word hw _ j _ hz h
    have hd := inner.2 _ hz
    simp only [apart,inside,side,decide_eq_decide,samePair,Bool.or_eq_true,
      Bool.and_eq_true,beq_iff_eq] at hd ep dp dis ⊢
    omega
  exact ⟨w,hc,outer,inner,ok,hw.1,hn,a,b+1,hm,hn',oe,od,all,rfl⟩

#print axioms executable_iff

private theorem front {w : Word} {e : Edge} (h : e ∈ pairsAtZero w) :
    ∃ t, CyclicEq w (e.1::e.2::t) := by
  cases w with
  | nil => simp [pairsAtZero] at h
  | cons z l =>
    obtain ⟨u,v,rfl,_⟩ := splitPair l h
    refine ⟨v++z::u,?_⟩
    simpa using swapCut (z::u) (e.1::e.2::v)

private theorem splitWord {l t : Word} {e d : Edge} (ha : apart e d)
    (hc : CyclicEq (e.1::e.2::l) (d.1::d.2::t)) :
    ∃ u v, l = u ++ d.1::d.2::v := by
  obtain ⟨i,h⟩ := hc
  rw [rotPos_eq_drop_append_take _ _ (by simp)] at h
  have hi := Nat.mod_lt i (show (e.1::e.2::l).length > 0 by simp)
  generalize i % (e.1::e.2::l).length = j at h hi
  match j with
  | 0 => simp at h; exact (ha.1 h.1).elim
  | 1 => simp at h; exact (ha.2.2.1 h.1).elim
  | k+2 =>
    have hk : k < l.length := by simp only [List.length_cons] at hi; omega
    rw [List.drop_succ_cons,List.drop_succ_cons,List.take_succ_cons,List.take_succ_cons] at h
    have t' := List.take_append_drop k l
    cases eq : l.drop k with
    | nil => have := List.drop_eq_nil_iff.mp eq; omega
    | cons x xs =>
      cases xs with
      | nil =>
        rw [eq,List.cons_append,List.nil_append] at h
        exact (ha.2.1 (List.cons.inj (List.cons.inj h).2).1).elim
      | cons y v =>
        rw [eq,List.cons_append,List.cons_append] at h
        obtain ⟨ex,ey,_⟩ := And.intro (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2)
        rw [eq,ex,ey] at t'
        exact ⟨l.take k,v,t'.symm⟩

private theorem present {p w z : Word} {e d : Edge}
    (ha : apart e d) (hc : CyclicEq p w) (he : e ∈ pairsAtZero w)
    (hz : CyclicEq p z) (hd : d ∈ pairsAtZero z) :
    ∃ u v, CyclicEq p (word e d u v) := by
  obtain ⟨l,hl⟩ := front he
  obtain ⟨t,ht⟩ := front hd
  have s := cyclicEq_trans hc hl
  have q := cyclicEq_trans (cyclicEq_symm s) (cyclicEq_trans hz ht)
  obtain ⟨u,v,rfl⟩ := splitWord ha q
  exact ⟨u,v,s⟩

theorem apart_of_nested {a b : Nat} {e d : Edge} (hab : a < b)
    (ep : samePair e.1 e.2 a (b+2)=true)
    (dp : samePair d.1 d.2 (a+1) (b+1)=true) : apart e d := by
  simp only [apart,samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ep dp ⊢
  omega

/-- The two separate basepoints are quantified independently. -/
def admits (p : Word) (x y : Nat) : Prop :=
  ∃ w e, CyclicEq p w ∧ samePair e.1 e.2 x y = true ∧ clear (pairsAtZero w) e

/-- An arbitrary input petal word, without any prescribed traversal cut,
edge order or orientation. There is no assumption of a common matching. -/
theorem arbitrary_iff {p : Word} (hp : IsPetalWord p) {a b : Nat} (hab : a < b) :
    (admits p a (b+2) ∧ admits p (a+1) (b+1)) ↔
      ∃ w, CyclicEq p w ∧ isValidXMW (pairsAtZero w) w.length a (b+1) = true := by
  constructor
  · rintro ⟨⟨w,e,hc,ep,he⟩,z,d,hz,dp,hd⟩
    have dis := apart_of_nested hab ep dp
    obtain ⟨u,v,c⟩ := present dis hc he.1 hz hd.1
    have x := c.isPetalWord hp
    have y := cyclicEq_trans c (turn e d u v)
    have test1 := test_of_clear (e:=e) x (cyclicEq_trans (cyclicEq_symm c) hc) he
    have test2 := test_of_clear (e:=d) (y.isPetalWord hp)
      (cyclicEq_trans (cyclicEq_symm y) hz) hd
    obtain ⟨q,hq,ok⟩ := (executable_iff x hab ep dp).mp ⟨test1,test2⟩
    exact ⟨q,cyclicEq_trans c hq,ok⟩
  · rintro ⟨w,hc,ok⟩
    have cf := ok
    simp only [isValidXMW,Bool.and_eq_true,List.any_eq_true] at cf
    obtain ⟨⟨⟨_,e,i,ep⟩,d,j,dp⟩,_⟩ := cf
    have dis := apart_of_nested hab ep dp
    obtain ⟨u,v,c⟩ := present dis hc i hc j
    have x := c.isPetalWord hp
    have t := (executable_iff x hab ep dp).mpr
      ⟨w,cyclicEq_trans (cyclicEq_symm c) hc,ok⟩
    obtain ⟨q,r,k,l,_⟩ := (common_iff x hab ep dp).mp t
    exact ⟨⟨q,e,cyclicEq_trans c r,ep,k⟩,q,d,cyclicEq_trans c r,dp,l⟩

#print axioms arbitrary_iff

/-- The same criterion after any sequence of the three allowed recuts.
An exchange in the right hand side is the actual relation of Moves.lean. -/
theorem recut_iff {p : Word} (hp : IsPetalWord p) :
    (∃ t a b, Recut p t ∧ a < b ∧ admits t a (b+2) ∧ admits t (a+1) (b+1)) ↔
      ∃ w z, Recut p w ∧ XMoveAtZero w z := by
  constructor
  · rintro ⟨t,a,b,r,hab,k⟩
    obtain ⟨w,c,ok⟩ := (arbitrary_iff (r.petal hp) hab).mp k
    have petal := c.isPetalWord (r.petal hp)
    simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨hm,hn⟩,oe⟩,od⟩,all⟩ := ok
    have h := petal.1
    exact ⟨w,_,r.cut c,h,by omega,a,b+1,hm,hn,oe,od,all,rfl⟩
  · rintro ⟨w,z,r,_,_,a,b,hab,hb,oe,od,all,_⟩
    have ha : a < b-1 := by omega
    refine ⟨w,a,b-1,r,ha,(arbitrary_iff (r.petal hp) ha).mpr
      ⟨w,cyclicEq_refl w,?_⟩⟩
    rw [show b-1+1=b by omega]
    simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true]
    exact ⟨⟨⟨⟨hab,hb⟩,oe⟩,od⟩,all⟩

#print axioms recut_iff

end HardPetal.Chords.Nested
