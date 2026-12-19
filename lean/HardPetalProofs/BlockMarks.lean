import GapReturn

/-! Contraction of a monochromatic interval in a cyclic matching with one
unmatched point. The marks distinguish both prescribed pairs as well as
the two open intervals on the height circle. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

def possible (p : Word) {α : Type} (f : Nat → α) : Prop :=
  ∃ u, CyclicEq p u ∧ ∀ e ∈ pairsAtZero u, f e.1 = f e.2

theorem possible.cut {α : Type} {f : Nat → α} (g : possible p f) (h : CyclicEq p q) :
    possible q f := by
  obtain ⟨u,hu,hm⟩ := g
  exact ⟨u,cyclicEq_trans (cyclicEq_symm h) hu,hm⟩

theorem possible.drop_two {α : Type} {f : Nat → α} (g : possible (x::y::p) f)
    (e : f x = f y) (ho : p.length%2=1) : possible p f := by
  obtain ⟨w,hw,hm⟩ := g
  obtain ⟨v,hv,hc⟩ := matching_contract ho hw
  refine ⟨v,hv,?_⟩
  intro t ht
  rcases hc with ⟨_,r⟩|⟨i,j,_,old,new⟩
  · exact hm t ((r _).mpr (.inr ht))
  rcases (new _).mp ht with rfl|h
  · exact (hm (i,x) ((old _).mpr (.inl rfl))).trans
      (e.trans (hm (y,j) ((old _).mpr (.inr (.inl rfl)))))
  · exact hm _ ((old _).mpr (.inr (.inr h)))

theorem possible.drop_even {p q : Word} {α : Type} {f : Nat → α} (g : possible (p++q) f)
    (he : p.length%2=0) (ho : q.length%2=1)
    (same : ∀ i ∈ p, ∀ j ∈ p, f i=f j) : possible q f := by
  match p with
  | [] => exact g
  | [_] => contradiction
  | a::b::l =>
    have h : f a = f b := same a (by simp) b (by simp)
    simp only [List.cons_append] at g
    simp only [List.length_cons] at he
    exact possible.drop_even (p:=l) (g.drop_two h (by simp; omega))
      (by omega) ho (fun i hi j hj => same _ (by simp [hi]) _ (by simp [hj]))

def mark (a b x : Nat) := (decide (x=a ∨ x=b),side a b x)
def colors (a b c d x : Nat) := (mark a d x,mark b c x)
def test (p : Word) (a b c d : Nat) := possible p (colors a b c d)

theorem same_mark :
    mark a b x = mark a b y ↔
    ((x=a ∨ x=b) ↔ (y=a ∨ y=b)) ∧
      ((min a b < x ∧ x < max a b) ↔ (min a b < y ∧ y < max a b)) := by
  simp only [mark,side,Prod.mk.injEq,decide_eq_decide]

theorem comm (a b x : Nat) : mark a b x = mark b a x := by
  simp [mark,side,min_comm,max_comm,or_comm]

theorem test.alt (h : test p a b c d) : test p c d a b := by
  obtain ⟨u,hc,hh⟩ := h
  refine ⟨u,hc,?_⟩
  intro e he
  have k := hh _ he
  simp only [colors,Prod.mk.injEq] at k ⊢
  rw [comm c,comm c,comm d,comm d]
  exact k.symm

theorem available {l : Word} (even : l.length%2=0) (hx : x ∈ l) :
    ∃ y, joins (pairsAdj l) x y := by
  match l with
  | [] => contradiction
  | [_] => contradiction
  | a::b::t =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|h
    · exact ⟨b,.inl (by simp [pairsAdj])⟩
    · exact ⟨a,.inr (by simp [pairsAdj])⟩
    simp only [List.length_cons] at even
    obtain ⟨y,h⟩ := available (by omega) h
    exact ⟨y,by simp only [joins,pairsAdj,List.mem_cons]; unfold joins at h; tauto⟩

theorem covered (hp : IsPetalWord p) (hx : x < p.length) (hy : y < p.length)
    (ne : x ≠ y) : (∃ z, joins (pairsAtZero p) x z) ∨
    (∃ z, joins (pairsAtZero p) y z) := by
  have mem (a : Nat) (ha : a < p.length) : a ∈ p :=
    hp.perm_range.mem_iff.mpr (List.mem_range.mpr ha)
  have h := mem x hx
  have k := mem y hy
  cases p with
  | nil => contradiction
  | cons a t =>
    have ev : t.length%2=0 := by have e:=hp.1; simp only [List.length_cons] at e; omega
    rcases List.mem_cons.mp h with rfl|hx'
    · right
      exact available ev ((List.mem_cons.mp k).resolve_left ne.symm)
    · left; exact available ev hx'

theorem no_loop {l : Word} (hn : l.Nodup) : (x,x) ∉ pairsAdj l := by
  match l with
  | [] | [_] => simp [pairsAdj]
  | a::b::t =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hn
    have h₁ : a ≠ b := fun e => h (by simp [e])
    have h₂ := no_loop (List.nodup_cons.mp hn).2
    simp [pairsAdj,h₂]
    grind

theorem force (hp : IsPetalWord p) (hx : x < p.length) (hy : y < p.length) (ne : x≠y)
    (h : ∀ t ∈ pairsAtZero p, mark x y t.1 = mark x y t.2) :
    joins (pairsAtZero p) x y := by
  have no (z : Nat) : (z,z) ∉ pairsAtZero p := by
    cases p with
    | nil => simp [pairsAtZero]
    | cons a t => exact no_loop (List.nodup_cons.mp hp.nodup).2
  have help (i j : Nat) (e : (i,j) ∈ pairsAtZero p) :
      ((i=x ∨ i=y) ↔ (j=x ∨ j=y)) ∧ i≠j :=
    ⟨(same_mark.mp (h _ e)).1,fun eq => by subst j; exact no i e⟩
  rcases covered hp hx hy ne with ⟨z,g|g⟩|⟨z,g|g⟩ <;>
    have u := help _ _ g <;> unfold joins <;> grind

theorem arms (hp : IsPetalWord p) (ha : a < p.length) (hb : b < p.length)
    (hc : c < p.length) (hd : d < p.length) (h₁ : a ≠ d) (h₂ : b ≠ c)
    (g : ∀ e ∈ pairsAtZero p, colors a b c d e.1 = colors a b c d e.2) :
    joins (pairsAtZero p) a d ∧ joins (pairsAtZero p) b c :=
  ⟨force hp ha hd h₁ (fun e he => congrArg Prod.fst (g e he)),
   force hp hb hc h₂ (fun e he => congrArg Prod.snd (g e he))⟩

def sw (a b c d x : Nat) :=
  if x=a then b else if x=b then a else if x=c then d else if x=d then c else x

structure Frame (N a b c d : Nat) : Prop where
  size : 5 ≤ N
  ha : a < N
  hb : b < N
  hc : c < N
  hd : d < N
  ab : Suc N a b
  cd : Suc N c d
  ac : a≠c
  ad : a≠d
  bc : b≠c
  bd : b≠d

theorem Frame.alt (h : Frame N a b c d) : Frame N c d a b :=
  ⟨h.size,h.hc,h.hd,h.ha,h.hb,h.cd,h.ab,h.ac.symm,h.bc.symm,h.ad.symm,h.bd.symm⟩

def circleX (p q : Word) : Prop :=
  ∃ a b c d, Frame p.length a b c d ∧ test p a b c d ∧ q=p.map (sw a b c d)

theorem fromX (hp : IsPetalWord p) (hx : XMoveAtZero p q) : circleX p q := by
  obtain ⟨_,hN,m,w,lt,le,⟨e,he,h₁⟩,⟨f,hf,h₂⟩,hall,rfl⟩ := hx
  refine ⟨m,m+1,w,w+1,⟨hN,by omega,by omega,by omega,le,.inl rfl,.inl rfl,
    by omega,by omega,by omega,by omega⟩,⟨p,cyclicEq_refl _,?_⟩,rfl⟩
  simp only [samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h₁ h₂
  intro t ht
  simp only [colors,Prod.mk.injEq,same_mark,
    min_eq_left (show m ≤ w+1 by omega),max_eq_right (show m ≤ w+1 by omega),
    min_eq_left (show m+1 ≤ w by omega),max_eq_right (show m+1 ≤ w by omega)]
  by_cases h : e=t
  · subst t; omega
  by_cases g : f=t
  · subst t; omega
  have s := disjoint_word hp e he t ht h
  have r := disjoint_word hp f hf t ht g
  have v := hall t ht
  have y : t.1≠m ∧ t.1≠w+1 ∧ t.2≠m ∧ t.2≠w+1 := by
    unfold apart at s; grind
  have z : t.1≠m+1 ∧ t.1≠w ∧ t.2≠m+1 ∧ t.2≠w := by
    unfold apart at r; grind
  clear h₁ h₂ s r
  simp only [validOtherPair,samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_decide,decide_eq_true_eq] at v
  rcases v with v|v
  · grind
  · constructor <;> constructor <;> omega

theorem ordinary (hp : IsPetalWord p) (hlt : a+2 ≤ c) (hle : c+1 < p.length)
    (ht : test p a (a+1) c (c+1)) :
    ∃ v, CyclicEq p v ∧ XMoveAtZero v (v.map (sw a (a+1) c (c+1))) := by
  obtain ⟨v,hv,g⟩ := ht
  have l := cyclicEq_length hv
  have hq : IsPetalWord v := by obtain ⟨i,rfl⟩ := hv; exact hp.rotPos i
  obtain ⟨h₁,h₂⟩ := arms (a:=a) (b:=a+1) (c:=c) (d:=c+1)
    hq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g
  have pair {x y : Nat} (h : joins (pairsAtZero v) x y) :
      ∃ e ∈ pairsAtZero v, samePair e.1 e.2 x y = true := by
    rcases h with h|h <;> exact ⟨_,h,by simp [samePair]⟩
  have odd := hq.1
  refine ⟨v,hv,hq.1,by omega,a,c,hlt,by omega,pair h₁,pair h₂,?_,rfl⟩
  intro e he
  have s := g e he
  simp only [colors,Prod.mk.injEq,same_mark,min_eq_left (show a+1 ≤ c by omega),
    max_eq_right (show a+1 ≤ c by omega)] at s
  simp only [validOtherPair,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,
    decide_eq_decide,decide_eq_true_eq]
  right; have := s.2.2; clear s; omega

end HardPetal.Block
#print axioms HardPetal.Block.possible.drop_even
#print axioms HardPetal.Block.fromX
#print axioms HardPetal.Block.ordinary
