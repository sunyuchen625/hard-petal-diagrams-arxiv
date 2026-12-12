import HardPetal.OmegaMatching

namespace HardPetal.Omega

private def indexAt (N b : Nat) (rev : Bool) (i : Nat) : Nat :=
  if rev then (if i ≤ b then b-i else b+N-i) else spin N b i

private def edgeIndex (N b : Nat) (rev : Bool) (i : Nat) : Nat :=
  indexAt N b rev (if rev then i+1 else i)

private def view (N : Nat) (rev : Bool) (x y : Nat) : Nat × Nat :=
  if rev then (N-1-y, N-1-x) else (x,y)

private theorem spin_mod {N r x : Nat} (hr : r<N) (hx : x<N) :
    (x+r)%N = spin N r x := by
  unfold spin
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem index_bounds {N b i : Nat} (hb : b<N) (hi : i<N) (rev : Bool) :
    indexAt N b rev i < N := by
  cases rev <;> simp [indexAt, spin] <;> split <;> omega

private theorem indexed_pair {N b i : Nat} (hb : b<N) (hi : i+1<N) (rev : Bool) :
    let j := edgeIndex N b rev i
    let j' := if j+1 = N then 0 else j+1
    (if rev then (j',j) else (j,j')) = (indexAt N b rev i, indexAt N b rev (i+1)) := by
  cases rev <;> simp only [edgeIndex, indexAt, spin, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq] <;> (repeat' first | split | split at *) <;> simp_all <;> omega

private theorem paired_image {N b i : Nat} (hb : b<N) (hi : i+1<N)
    (ho : N%2=1) (hp : i%2=1) (rev : Bool) :
    Paired N b (edgeIndex N b rev i) := by
  cases rev <;> simp only [Paired, edgeIndex, indexAt, spin, Bool.false_eq_true, ↓reduceIte] <;> (repeat' first | split | split at *) <;> omega

private theorem paired_preimage {N b j : Nat} (hb : b<N) (hj : j<N)
    (ho : N%2=1) (hp : Paired N b j) (rev : Bool) :
    ∃ i, i+1<N ∧ i%2=1 ∧ edgeIndex N b rev i = j := by
  let d := if b ≤ j then j-b else j+N-b
  have hd : d<N := by dsimp [d]; split <;> omega
  change d%2=1 at hp
  cases rev
  · refine ⟨d, by omega, hp, ?_⟩
    simp only [edgeIndex, indexAt, spin, Bool.false_eq_true, ↓reduceIte, d]
    (repeat' first | split | split at *) <;> omega
  · refine ⟨N-1-d, by omega, by omega, ?_⟩
    simp only [edgeIndex, indexAt, ↓reduceIte, d]
    (repeat' first | split | split at *) <;> omega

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

private def base (N s : Nat) (rev : Bool) : Nat :=
  if rev then N-1-s%N else s%N

private theorem base_lt {N : Nat} (hN : 0<N) (s : Nat) (rev : Bool) : base N s rev<N := by
  have := Nat.mod_lt s hN
  cases rev <;> simp [base] <;> omega

private theorem orbit_get (N : Nat) (f : Nat → Nat) (r s : Nat) (rev : Bool) {i : Nat}
    (hi : i<N) :
    let q := orbitWord ((List.range N).map f) r s rev
    let a := spin N r (f (indexAt N (base N s rev) rev i))
    q[i]! = if rev then N-1-a else a := by
  have hN : 0<N := by omega
  have hs := Nat.mod_lt s hN
  have hadd : (i+s)%N = spin N (s%N) i := by
    rw [← spin_mod hs hi, Nat.add_mod_mod]
  cases rev <;>
    simp only [orbitWord, List.length_map, List.length_range, Bool.false_eq_true, ↓reduceIte,
      base, indexAt]
  · rw [getElem!_pos _ _ (by simpa using hi), rotPos_getElem (by simpa using hN)]
    simp [hadd]
  · rw [getElem!_pos _ _ (by simpa using hi), rotPos_getElem (by simpa using hN)]
    simp only [symWord, List.getElem_map, List.getElem_reverse, List.length_reverse, List.length_map,
      List.length_range, List.getElem_range, hadd]
    congr 3
    unfold spin
    (repeat' first | split | split at *) <;> omega

private def liftedEdge (N r : Nat) (rev : Bool) (e : Nat × Nat) :=
  view N rev (spin N r e.1) (spin N r e.2)

private theorem orbit_edge (N : Nat) (f : Nat → Nat) (r s : Nat) (rev : Bool) {i : Nat}
    (hi : i+1<N) :
    let q := orbitWord ((List.range N).map f) r s rev
    (q[i]!,q[i+1]!) =
      liftedEdge N r rev (wordEdge N f (edgeIndex N (base N s rev) rev i)) := by
  dsimp only
  rw [orbit_get N f r s rev (by omega : i<N), orbit_get N f r s rev hi]
  have h := indexed_pair (base_lt (by omega : 0<N) s rev) hi rev
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h ⊢
  · simp only [liftedEdge, view, wordEdge, Bool.false_eq_true, ↓reduceIte]
    rw [h.2, h.1]
  · simp only [liftedEdge, view, wordEdge, ↓reduceIte]
    rw [h.1, h.2]

private theorem orbit_pairs {N : Nat} (ho : N%2=1) (f : Nat → Nat) (r s : Nat)
    (rev : Bool) (e : Nat × Nat) :
    e ∈ pairsAtZero (orbitWord ((List.range N).map f) r s rev) ↔
      ∃ j, j<N ∧ Paired N (base N s rev) j ∧ e=liftedEdge N r rev (wordEdge N f j) := by
  rw [pairsAtZero_indices]
  simp only [orbitWord_length, List.length_map, List.length_range]
  have hb := base_lt (by omega : 0<N) s rev
  constructor
  · rintro ⟨i, hi, hp, rfl⟩
    refine ⟨edgeIndex N (base N s rev) rev i, ?_, paired_image hb hi ho hp rev,
      orbit_edge N f r s rev hi⟩
    apply index_bounds hb
    cases rev <;> simp <;> omega
  · rintro ⟨j,hj,hp,rfl⟩
    obtain ⟨i,hi,hip,rfl⟩ := paired_preimage hb hj ho hp rev
    exact ⟨i,hi,hip,(orbit_edge N f r s rev hi).symm⟩

private def lower (N m w : Nat) (rev : Bool) := if rev then N-2-w else m
private def upper (N m w : Nat) (rev : Bool) := if rev then N-2-m else w

private theorem normalize_outer {N m w x y : Nat} (rev : Bool)
    (hm : m+2≤w) (hw : w+1<N) (hx : x<N) (hy : y<N)
    (h : samePair (view N rev x y).1 (view N rev x y).2 m (w+1)=true) :
    samePair x y (lower N m w rev) (upper N m w rev+1) = true := by
  cases rev
  · exact h
  · simp only [view, lower, upper, ↓reduceIte, samePair, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at *
    omega

private theorem normalize_inner {N m w x y : Nat} (rev : Bool)
    (hm : m+2≤w) (hw : w+1<N) (hx : x<N) (hy : y<N)
    (h : samePair (view N rev x y).1 (view N rev x y).2 (m+1) w=true) :
    samePair x y (lower N m w rev+1) (upper N m w rev) = true := by
  cases rev
  · exact h
  · simp only [view, lower, upper, ↓reduceIte, samePair, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at *
    omega

private theorem valid_iff (m w x y : Nat) :
    validOtherPair m w x y = true ↔ samePair x y m (w+1) = true ∨
      samePair x y (m+1) w = true ∨ ((m+2≤x ∧ x≤w-1) ↔ (m+2≤y ∧ y≤w-1)) := by
  simp [validOtherPair, or_assoc]
  simp only [← Bool.decide_and, decide_eq_decide]

private theorem normalize_valid {N m w x y : Nat} (rev : Bool)
    (hm : m+2≤w) (hw : w+1<N) (hx : x<N) (hy : y<N)
    (h : validOtherPair m w (view N rev x y).1 (view N rev x y).2=true) :
    validOtherPair (lower N m w rev) (upper N m w rev) x y = true := by
  rw [valid_iff] at h ⊢
  rcases h with h|h|h
  · exact Or.inl (normalize_outer rev hm hw hx hy h)
  · exact Or.inr (Or.inl (normalize_inner rev hm hw hx hy h))
  · right; right
    cases rev
    · exact h
    · simp [view, lower, upper] at *
      omega

theorem wordEdge_bounds {N : Nat} {f : Nat → Nat}
    (hf : ∀ j, j<N → f j<N) {i : Nat} (hi : i<N) :
    (wordEdge N f i).1<N ∧ (wordEdge N f i).2<N := by
  refine ⟨hf i hi, hf _ ?_⟩
  split <;> omega

/-- A candidate census with a forced invalid pair rules out the two reducing
moves on every position shift, height rotation and simultaneous reflection. -/
theorem orbit_rigid {N : Nat} {f : Nat → Nat} (hN : 5≤N) (ho : N%2=1)
    (hf : ∀ j, j<N → f j<N)
    (hgap : ∀ j, j<N → ¬Suc N (wordEdge N f j).1 (wordEdge N f j).2 ∧
                        ¬Suc N (wordEdge N f j).2 (wordEdge N f j).1)
    (hblock : ∀ b r m w u v, b<N → r<N → m+2≤w → w+1<N → u<v → v<N →
      Paired N b u → Paired N b v → Distinguished N r m w (wordEdge N f u) (wordEdge N f v) →
      BlockedRow N b r m w (wordEdge N f))
    (s r : Nat) (hr : r<N) (rev : Bool) (q : Word) :
    let p := orbitWord ((List.range N).map f) r s rev
    (¬TMinusAtHead p q) ∧ (¬XMoveAtZero p q) := by
  let p := orbitWord ((List.range N).map f) r s rev
  let b := base N s rev
  have hb : b<N := base_lt (by omega) s rev
  have hlen : p.length=N := by simp [p, orbitWord_length]
  have bounds {j : Nat} (hj : j<N) :
      spin N r (wordEdge N f j).1<N ∧ spin N r (wordEdge N f j).2<N :=
    ⟨spin_lt hr (wordEdge_bounds hf hj).1, spin_lt hr (wordEdge_bounds hf hj).2⟩
  constructor
  · rintro ⟨x,y,rest,he,hunit,_⟩
    change p=x::y::rest at he
    have h := orbit_edge N f r s rev (i := 0) (by omega)
    change (p[0]!, p[1]!) = _ at h
    rw [he] at h
    let j := edgeIndex N b rev 0
    have hj : j<N := by
      apply index_bounds hb
      cases rev <;> simp <;> omega
    have hx := (bounds hj).1
    have hy := (bounds hj).2
    let a := (wordEdge N f j).1
    let c := (wordEdge N f j).2
    change spin N r a < N at hx
    change spin N r c < N at hy
    change (x,y)=view N rev (spin N r a) (spin N r c) at h
    have adj : spin N r a+1=spin N r c ∨ spin N r c+1=spin N r a := by
      cases rev <;> simp [view] at h <;> omega
    have ha : a<N := (wordEdge_bounds hf hj).1
    have hc : c<N := (wordEdge_bounds hf hj).2
    have gap : ¬Suc N a c ∧ ¬Suc N c a := hgap j hj
    exact adj.elim (fun h => gap.1 (spin_suc_of_unit hr ha hc h))
      (fun h => gap.2 (spin_suc_of_unit hr hc ha h))
  · rintro ⟨_,_,m,w,hm,hw,⟨e,he,hout⟩,⟨g,hg,hin⟩,hall,_⟩
    change w+1<p.length at hw
    rw [hlen] at hw
    obtain ⟨u,hu,pu,rfl⟩ := (orbit_pairs ho f r s rev e).mp he
    obtain ⟨v,hv,pv,rfl⟩ := (orbit_pairs ho f r s rev g).mp hg
    have out := normalize_outer rev hm hw (bounds hu).1 (bounds hu).2 hout
    have inn := normalize_inner rev hm hw (bounds hv).1 (bounds hv).2 hin
    let m' := lower N m w rev
    let w' := upper N m w rev
    have hm' : m'+2≤w' := by cases rev <;> simp [m',w',lower,upper] <;> omega
    have hw' : w'+1<N := by cases rev <;> simp [w',upper] <;> omega
    have hne : u≠v := by
      rintro rfl
      simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at out inn
      change lower N m w rev + 2 ≤ upper N m w rev at hm'
      omega
    have blocked : BlockedRow N b r m' w' (wordEdge N f) := by
      by_cases huv : u<v
      · exact hblock b r m' w' u v hb hr hm' hw' huv hv pu pv (Or.inl ⟨out,inn⟩)
      · exact hblock b r m' w' v u hb hr hm' hw' (by omega) hu pv pu (Or.inr ⟨out,inn⟩)
    obtain ⟨t,ht,pt,bad⟩ := blocked
    have mem := (orbit_pairs ho f r s rev (liftedEdge N r rev (wordEdge N f t))).mpr
      ⟨t,ht,pt,rfl⟩
    have good := normalize_valid rev hm hw (bounds ht).1 (bounds ht).2 (hall _ mem)
    rw [show validOtherPair (lower N m w rev) (upper N m w rev)
      (spin N r (wordEdge N f t).1) (spin N r (wordEdge N f t).2) = false from bad] at good
    contradiction

end HardPetal.Omega
