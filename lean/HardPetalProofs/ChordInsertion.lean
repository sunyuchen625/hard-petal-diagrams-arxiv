import ChordContract

/-! The converse construction leaves the original height cut fixed.
For an isolated pair a < b, insert heights a+1,a+2 and exchange with
parameters m = a, w = b+1. The exchange base may be a new entry. -/
namespace HardPetal.Chords

def joins (P : Matching) (a b : Nat) : Prop := (a,b) ∈ P ∨ (b,a) ∈ P

def uniform (P : Matching) (a b : Nat) : Prop :=
  ∀ e ∈ P, side a b e.1 = side a b e.2

def fits (P : Matching) (a b : Nat) : Prop :=
  joins P a (b+2) ∧ joins P (a+1) (b+1) ∧ uniform P (a+1) (b+1)

private theorem joined {P : Matching} {a b : Nat} (h : joins P a b) :
    ∃ e ∈ P, samePair e.1 e.2 a b = true := by
  rcases h with h|h
  · exact ⟨_,h,by simp [samePair]⟩
  · exact ⟨_,h,by simp [samePair]⟩

theorem fits_exchange {p : Word} {a b : Nat} (ho : p.length%2=1) (hN : p.length ≥ 5)
    (hab : a < b) (hb : b+2 < p.length) (h : fits (pairsAtZero p) a b) :
    ∃ q, XMoveAtZero p q := by
  refine ⟨_,ho,hN,a,b+1,by omega,hb,joined h.1,joined h.2.1,?_,rfl⟩
  intro e he
  have hm := h.2.2 e he
  simp only [validOtherPair,Bool.or_eq_true,beq_iff_eq]
  right
  simp only [side,decide_eq_decide,Bool.and_eq_true,decide_eq_true_eq] at hm ⊢
  omega

private def liftEdge (a : Nat) (e : Edge) : Edge :=
  (gShift (a+1) e.1,gShift (a+1) e.2)

private theorem lifted_side {a b c : Nat} (h : c ≠ b-1) (hab : a < b) :
    side (a+1) (b+1) (gShift (a+1) c) = side a b c := by
  by_cases h₁ : c < a+1
  · rw [gShift,ite_eq_left h₁]; simp only [side,decide_eq_decide]; omega
  · rw [gShift,ite_eq_right h₁]; simp only [side,decide_eq_decide]; omega

private theorem all_lifted {u : Word} {a b : Nat} (hn : b-1 ∉ u) (hab : a < b)
    (h : uniform (pairsAdj u) a b) :
    uniform (pairsAdj (u.map (gShift (a+1)))) (a+1) (b+1) := by
  rw [pairsAdj_map]
  intro e he
  obtain ⟨⟨c,d⟩,hf,rfl⟩ := List.mem_map.mp he
  obtain ⟨p,q⟩ := mem_pairsAdj_mem' _ _ _ hf
  have c' : c ≠ b-1 := by intro eq; exact hn (eq ▸ p)
  have d' : d ≠ b-1 := by intro eq; exact hn (eq ▸ q)
  simp only [lifted_side c' hab,lifted_side d' hab]
  exact h _ hf

private def copied (l t : Word) (a b : Nat) : Prop :=
  ∀ e ∈ pairsAdj l, e.1 ≠ b-1 → e.2 ≠ b-1 → liftEdge a e ∈ pairsAdj t

private theorem copy_head (a b c d : Nat) (l t s : Word) (e : Edge)
    (h : pairsAdj t = e::pairsAdj (l.map (gShift (a+1)))) (u : c = b-1 ∨ d = b-1)
    (ht : pairsAdj t ⊆ pairsAdj s) : copied (c::d::l) s a b := by
  intro f hf h₁ h₂
  rw [pairsAdj,List.mem_cons] at hf
  apply ht
  rw [h,pairsAdj_map]
  rcases hf with rfl|hf
  · simp only at h₁ h₂; omega
  · exact .tail _ (List.mem_map.mpr ⟨_,hf,rfl⟩)

private theorem split_pair {a b : Nat} (l : Word) (hab : a+1 < b)
    (hl : l.length%2=0) (hn : l.Nodup) (hc : b-1 ∈ l) (h : uniform (pairsAdj l) a b) :
    ∃ j r, j ≤ l.length ∧
      let t := tPlusAt l j (a+1) r
      copied l t a b ∧ joins (pairsAdj t) (a+1) (b+1) ∧ uniform (pairsAdj t) (a+1) (b+1) := by
  match l with
  | [] => contradiction
  | [_] => contradiction
  | c::d::t =>
    obtain ⟨hc',ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hd',ht'⟩ := List.nodup_cons.mp ht
    have hcd : c ≠ d := by intro he; exact hc' (by simp [he])
    have htop := h (c,d) (by simp [pairsAdj])
    have hrest : uniform (pairsAdj t) a b := fun e he => h _ (.tail _ he)
    have ht0 : t.length%2=0 := by simp only [List.length_cons] at hl; omega
    by_cases h₁ : c = b-1
    · have hn' : b-1 ∉ t := by intro ht; exact hc' (by simp [h₁,ht])
      have all := all_lifted hn' (show a<b by omega) hrest
      have eq : gShift (a+1) c = b+1 := by unfold gShift; split <;> omega
      refine ⟨1,false,by simp,?_⟩
      have shape : tPlusAt (c::d::t) 1 (a+1) false =
          (b+1)::(a+1)::(a+2)::gShift (a+1) d::t.map (gShift (a+1)) := by
        simp [tPlusAt,eq]
      dsimp only
      rw [shape]
      refine ⟨?_,.inr (by simp [pairsAdj]),?_⟩
      · exact copy_head a b c d t ((a+2)::gShift (a+1) d::t.map (gShift (a+1))) _
          (a+2,gShift (a+1) d) rfl (.inl h₁) (fun _ hx => .tail _ hx)
      · intro e he
        simp only [pairsAdj,List.mem_cons] at he
        rcases he with rfl|rfl|he
        · simp only [side,decide_eq_decide]; omega
        · simp only [side,decide_eq_decide] at htop
          have hd : a+1 ≤ d := by omega
          simp only [gShift,ite_eq_right (Nat.not_lt.mpr hd),side,decide_eq_decide]
          omega
        · exact all _ he
    by_cases h₂ : d = b-1
    · have hn' : b-1 ∉ t := by intro ht; exact hd' (by simp [h₂,ht])
      have all := all_lifted hn' (show a<b by omega) hrest
      have eq : gShift (a+1) d = b+1 := by unfold gShift; split <;> omega
      refine ⟨1,true,by simp,?_⟩
      have shape : tPlusAt (c::d::t) 1 (a+1) true =
          gShift (a+1) c::(a+2)::(a+1)::(b+1)::t.map (gShift (a+1)) := by
        simp [tPlusAt,eq]
      dsimp only
      rw [shape]
      refine ⟨?_,.inl (by simp [pairsAdj]),?_⟩
      · exact copy_head a b c d t ((a+1)::(b+1)::t.map (gShift (a+1))) _
          (a+1,b+1) rfl (.inr h₂) (fun _ hx => .tail _ hx)
      · intro e he
        simp only [pairsAdj,List.mem_cons] at he
        rcases he with rfl|rfl|he
        · simp only [side,decide_eq_decide] at htop
          have hc : a+1 ≤ c := by omega
          simp only [gShift,ite_eq_right (Nat.not_lt.mpr hc),side,decide_eq_decide]
          omega
        · simp only [side,decide_eq_decide]; omega
        · exact all _ he
    have mem : b-1 ∈ t := by simpa [Ne.symm h₁,Ne.symm h₂] using hc
    obtain ⟨j,r,hj,hkeep,hjoin,hval⟩ := split_pair t hab ht0 ht' mem hrest
    refine ⟨j+2,r,by simp only [List.length_cons]; omega,?_⟩
    have shape : tPlusAt (c::d::t) (j+2) (a+1) r =
        gShift (a+1) c::gShift (a+1) d::tPlusAt t j (a+1) r := by
      simp [tPlusAt]
    dsimp only
    rw [shape]
    refine ⟨?_,?_,?_⟩
    · intro e he hne hne'
      rw [pairsAdj,List.mem_cons] at he ⊢
      rcases he with rfl|he
      · exact .inl rfl
      · exact .inr (hkeep _ he hne hne')
    · rcases hjoin with h|h
      · exact .inl (.tail _ h)
      · exact .inr (.tail _ h)
    · intro e he
      rw [pairsAdj,List.mem_cons] at he
      rcases he with rfl|he
      · rw [lifted_side h₁ (by omega),lifted_side h₂ (by omega)]
        exact htop
      · exact hval _ he

private theorem outer {l : Word} {a b : Nat} (hab : a < b) (h : joins (pairsAdj l) a b) :
    joins (pairsAdj (l.map (gShift (a+1)))) a (b+2) := by
  have h₁ : gShift (a+1) a = a := by simp [gShift]
  have h₂ : gShift (a+1) b = b+2 := by simp [gShift,show ¬ b<a+1 by omega]
  rw [pairsAdj_map]
  rcases h with h|h
  · exact .inl (List.mem_map.mpr ⟨(a,b),h,by simp [h₁,h₂]⟩)
  · exact .inr (List.mem_map.mpr ⟨(b,a),h,by simp [h₁,h₂]⟩)

private theorem split_outer {l t : Word} {a b : Nat} (hab : a+1 < b)
    (h : joins (pairsAdj l) a b) (hc : copied l t a b) : joins (pairsAdj t) a (b+2) := by
  have h₁ : gShift (a+1) a = a := by simp [gShift]
  have h₂ : gShift (a+1) b = b+2 := by simp [gShift,show ¬ b<a+1 by omega]
  rcases h with h|h
  · left
    simpa [liftEdge,h₁,h₂] using hc (a,b) h (by simp; omega) (by simp; omega)
  · right
    simpa [liftEdge,h₁,h₂] using hc (b,a) h (by simp; omega) (by simp; omega)

theorem realization {z a b : Nat} {l : Word}
    (hp : IsPetalWord (z::l)) (hab : a < b) (hb : b < (z::l).length)
    (h : joins (pairsAdj l) a b) (hu : uniform (pairsAdj l) a b) :
    ∃ q w, TPlusStep (z::l) q ∧ CyclicEq q w ∧ fits (pairsAtZero w) a b := by
  have hl : l.length%2=0 := by have := hp.1; simp only [List.length_cons] at this; omega
  have ho := outer hab h
  have step : TPlusStep (z::l) (gShift (a+1) z::(a+1)::(a+2)::l.map (gShift (a+1))) :=
    ⟨1,a+1,false,by simp,by omega,by simp [tPlusAt]⟩
  by_cases adj : b = a+1
  · subst b
    refine ⟨_,_,step,cyclicEq_refl _,?_,.inl (by simp [pairsAtZero,pairsAdj]),?_⟩
    · rcases ho with ho|ho
      · exact .inl (.tail _ ho)
      · exact .inr (.tail _ ho)
    · intro e _; simp only [side,decide_eq_decide]; omega
  have hm : b-1 ∈ z::l := hp.perm_range.mem_iff.mpr (List.mem_range.mpr (by omega))
  rcases List.mem_cons.mp hm with e|e
  · have hn : b-1 ∉ l := by rw [e]; exact (List.nodup_cons.mp hp.nodup).1
    have eq : gShift (a+1) z = b+1 := by unfold gShift; split <;> omega
    have hcut := swapCut [gShift (a+1) z,a+1] ((a+2)::l.map (gShift (a+1)))
    refine ⟨_,_,step,hcut,?_⟩
    simp only [List.cons_append,pairsAtZero,pairsAdj_append_even _
      _ (show (l.map (gShift (a+1))).length%2=0 by simpa using hl),eq,pairsAdj]
    refine ⟨?_,.inr (by simp),?_⟩
    · rcases ho with ho|ho
      · exact .inl (List.mem_append.mpr (.inl ho))
      · exact .inr (List.mem_append.mpr (.inl ho))
    · intro e he
      simp only [List.mem_append,List.mem_singleton] at he
      rcases he with he|rfl
      · exact all_lifted hn hab hu e he
      · simp only [side,decide_eq_decide]; omega
  · obtain ⟨j,r,hj,hc,hjoin,huni⟩ :=
      split_pair l (by omega) hl (List.nodup_cons.mp hp.nodup).2 e hu
    have hi : TPlusStep (z::l) (gShift (a+1) z::tPlusAt l j (a+1) r) :=
      ⟨j+1,a+1,r,by simp [hj],by omega,by simp [tPlusAt]⟩
    exact ⟨_,_,hi,cyclicEq_refl _,split_outer (by omega) h hc,hjoin,huni⟩


def direct (p : Word) : Prop := ∃ q w v, TPlusStep p q ∧ CyclicEq q w ∧ XMoveAtZero w v

def inClosure (p : Word) : Prop := ∃ r q w v, Recut p r ∧ TPlusStep r q ∧
    Recut q w ∧ XMoveAtZero w v

theorem direct_in_closure {p : Word} (h : direct p) : inClosure p := by
  obtain ⟨q,w,v,i,c,x⟩ := h
  exact ⟨_,_,_,_,.refl _,i,.cut (.refl _) c,x⟩

theorem closure_to_chord {p : Word} (hp : IsPetalWord p) (h : inClosure p) : someChord p := by
  obtain ⟨r,q,w,v,hr,hi,hw,hx⟩ := h
  have hp' := hr.petal hp
  have hq : IsPetalWord q := by
    obtain ⟨j,m,s,hj,hm,rfl⟩ := hi
    exact hp'.tPlusAt _ _ hj hm s
  have ht : hasAtCut true w := ⟨_,cyclicEq_refl _,two_of_exchange (hw.petal hq) hx⟩
  rw [← hasAtCut_one]
  exact recut_pull hp hr ((hasAtCut_one _).mpr
    (after_contraction hp' hi (recut_pull hq hw ht)))

private theorem no_loop {x : Nat} (w : Word) (hd : w.Nodup) : (x,x) ∉ pairsAdj w := by
  match w with
  | [] | [_] => simp [pairsAdj]
  | a::b::t =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hd
    have ht := (List.nodup_cons.mp h₂).2
    intro hm
    rcases List.mem_cons.mp (show (x,x) ∈ (a,b)::pairsAdj t from hm) with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact h₁ (by simp)
    · exact no_loop t ht e

private theorem ordered {z : Nat} {l : Word} (hp : IsPetalWord (z::l)) (hs : isolated (z::l)) :
    ∃ a b, a < b ∧ b < (z::l).length ∧ joins (pairsAdj l) a b ∧ uniform (pairsAdj l) a b := by
  obtain ⟨x,y,h,hu⟩ := hs
  have hn : x ≠ y := by
    intro hxy
    subst y
    exact no_loop l (List.nodup_cons.mp hp.nodup).2 h
  obtain ⟨hx,hy⟩ := mem_pairsAtZero_mem h
  by_cases hxy : x < y
  · exact ⟨x,y,hxy,hp.mem_lt hy,.inl h,hu⟩
  · refine ⟨y,x,by omega,hp.mem_lt hx,.inr h,?_⟩
    intro e he
    simpa only [side,Nat.min_comm y x,Nat.max_comm y x] using hu e he

theorem chord_to_direct {p : Word} (hp : IsPetalWord p) (hN : 5 ≤ p.length)
    (h : someChord p) : direct p := by
  obtain ⟨_,⟨k,rfl⟩,hs⟩ := h
  have hex (u : Word) (hu : IsPetalWord u) (hn : 5 ≤ u.length) (h : isolated u) : direct u := by
    cases u with
    | nil => simp at hn
    | cons z t =>
      obtain ⟨a,b,hab,hb,hj,hs⟩ := ordered hu h
      obtain ⟨q,w,hi,hc,hf⟩ := realization hu hab hb hj hs
      have len : w.length = (z::t).length + 2 := by
        rw [← cyclicEq_length hc]
        obtain ⟨j,m,s,hj,_,rfl⟩ := hi
        exact tPlusAt_length _ _ _ _ hj
      have ho := hu.1
      obtain ⟨v,hv⟩ := fits_exchange (by omega) (by omega) hab (by omega) hf
      exact ⟨q,w,v,hi,hc,hv⟩
  obtain ⟨_,w,v,⟨j,m,s,hj,hm,rfl⟩,hc,hv⟩ := hex _ (hp.rotPos k) (by simpa) hs
  rw [rotPos_length] at hm hj
  obtain ⟨j',hj',he⟩ := tPlusAt_rotPos_cyclicEq_gen p (by omega) k j m hj s
  exact ⟨_,w,v,⟨j',m,s,by omega,hm,rfl⟩,cyclicEq_trans (cyclicEq_symm he) hc,hv⟩

/-- An exchange somewhere in the full one-insertion layer exists iff
an exchange is possible after a single ordinary insertion in p, using
just the exchange basepoint. Both are decided by scanning the old edges. -/
theorem isolated_criterion {p : Word} (hp : IsPetalWord p) (hn : 5 ≤ p.length) :
    (inClosure p ↔ someChord p) ∧ (someChord p ↔ direct p) ∧ (direct p ↔ 1 ∈ tests p) := by
  have h₁ : inClosure p → someChord p := closure_to_chord hp
  have h₂ : someChord p → direct p := chord_to_direct hp hn
  have h₃ : direct p → inClosure p := direct_in_closure
  exact ⟨⟨h₁,h₃ ∘ h₂⟩,⟨h₂,h₁ ∘ h₃⟩,⟨(tests_iff hp.1).mpr ∘ h₁ ∘ h₃,h₂ ∘ (tests_iff hp.1).mp⟩⟩

end HardPetal.Chords
#print axioms HardPetal.Chords.realization
#print axioms HardPetal.Chords.closure_to_chord
#print axioms HardPetal.Chords.chord_to_direct
#print axioms HardPetal.Chords.isolated_criterion

