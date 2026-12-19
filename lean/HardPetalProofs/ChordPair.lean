import ChordRuns

/-! Chords and symmetries. Throughout, a pair records traversal order.
We allow a height cut to pass an endpoint. That operation reverses both
side marks for every pair disjoint from the chord in question. -/
namespace HardPetal.Chords

abbrev Edge := Nat × Nat
abbrev Matching := List Edge

def inside (e f : Edge) : Prop := side e.1 e.2 f.1 = side e.1 e.2 f.2

def clear (P : Matching) (e : Edge) : Prop :=
  e ∈ P ∧ ∀ f ∈ P, inside e f

def single (P : Matching) : Prop := ∃ e, clear P e

def double (P : Matching) : Prop := ∃ e f, e ≠ f ∧ clear P e ∧ clear P f

def someChord (p : Word) : Prop := ∃ q, CyclicEq p q ∧ isolated q

theorem single_iff (p : Word) : single (pairsAtZero p) ↔ isolated p := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩; exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩; exact ⟨(a,b),h⟩

theorem inside_self (e : Edge) : inside e e := by
  simp only [inside,side,decide_eq_decide]; omega

def apart (e f : Edge) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def disjoint (P : Matching) : Prop := ∀ e ∈ P, ∀ f ∈ P, e ≠ f → apart e f

theorem disjoint_adj (l : Word) (hn : l.Nodup) : disjoint (pairsAdj l) := by
  match l with
  | [] | [_] => simp [disjoint,pairsAdj]
  | a::b::t =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp hn
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp h
    have fresh : ∀ e ∈ pairsAdj t, apart (a,b) e := by
      rintro ⟨c,d⟩ he
      obtain ⟨hc,hd⟩ := mem_pairsAdj_mem' t c d he
      simp only [apart]
      exact ⟨fun h => ha (by simp [h,hc]),fun h => ha (by simp [h,hd]),
        fun h => hb (h.symm ▸ hc),fun h => hb (h.symm ▸ hd)⟩
    simp only [disjoint,pairsAdj,List.mem_cons]
    rintro e (rfl|he) f (rfl|hf) hne
    · exact (hne rfl).elim
    · exact fresh _ hf
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := fresh _ he
      exact ⟨Ne.symm h₁,Ne.symm h₃,Ne.symm h₂,Ne.symm h₄⟩
    · exact disjoint_adj t ht e he f hf hne

theorem disjoint_word {p : Word} (hp : IsPetalWord p) : disjoint (pairsAtZero p) := by
  cases p with
  | nil => simp [disjoint,pairsAtZero]
  | cons a t => exact disjoint_adj t (List.nodup_cons.mp hp.nodup).2

theorem interchange {P : Matching} (hd : disjoint P) {e f : Edge}
    (he : e ∈ P) (hf : f ∈ P) (h : inside e f) : inside f e := by
  by_cases eq : e = f
  · subst f; exact h
  have := hd _ he _ hf eq
  simp only [apart,inside,side,decide_eq_decide] at this h ⊢
  omega

theorem two_of_exchange {p v : Word} (hp : IsPetalWord p) (hx : XMoveAtZero p v) :
    double (pairsAtZero p) := by
  obtain ⟨_,_,m,w,hle,_,⟨e,he,h₁⟩,⟨f,hf,h₂⟩,hall,_⟩ := hx
  simp only [samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h₁ h₂
  have hne : e ≠ f := by intro h; subst f; omega
  refine ⟨e,f,hne,⟨he,?_⟩,hf,?_⟩
  · intro t ht
    by_cases h : e = t
    · subst t; exact inside_self _
    by_cases g : f = t
    · subst t; simp only [inside,side,decide_eq_decide]; omega
    have d₁ := disjoint_word hp _ he _ ht h
    have d₂ := disjoint_word hp _ hf _ ht g
    have hv := hall _ ht
    simp only [apart,inside,side,validOtherPair,samePair,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,decide_eq_decide,decide_eq_true_eq] at d₁ d₂ hv ⊢
    omega
  · intro t ht
    have hv := hall _ ht
    simp only [inside,side,validOtherPair,samePair,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,decide_eq_decide,decide_eq_true_eq] at hv ⊢
    omega

/-- The symmetries used here are exactly the three symmetry rules of StepM. -/
inductive Recut : Word → Word → Prop
  | refl (p) : Recut p p
  | cut {p q r} : Recut p q → CyclicEq q r → Recut p r
  | turn {p q} : Recut p q → Recut p (rotHeight q)
  | flip {p q} : Recut p q → Recut p (symWord q)

theorem Recut.petal {p q : Word} (h : Recut p q) (hp : IsPetalWord p) : IsPetalWord q := by
  induction h with
  | refl => exact hp
  | cut _ c ih => obtain ⟨k,rfl⟩ := c; exact ih.rotPos k
  | turn _ ih => exact ih.rotHeight
  | flip _ ih => exact ih.symWord

def quota (two : Bool) (P : Matching) : Prop := if two then double P else single P

def hasAtCut (two : Bool) (p : Word) : Prop :=
  ∃ q, CyclicEq p q ∧ quota two (pairsAtZero q)

theorem hasAtCut_one (p : Word) : hasAtCut false p ↔ someChord p := by
  simp [hasAtCut,quota,someChord,single_iff]

theorem quota_pull {P Q : Matching} {two : Bool} (φ : Edge → Edge)
    (edges : ∀ f, f ∈ Q ↔ ∃ e ∈ P, φ e = f)
    (pull : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → inside (φ e) (φ f) → inside e f)
    (h : quota two Q) : quota two P := by
  have go : ∀ g, clear Q g → ∃ e, clear P e ∧ φ e = g := by
    rintro g ⟨hg,hclear⟩
    obtain ⟨e,he,rfl⟩ := (edges _).mp hg
    refine ⟨e,⟨he,?_⟩,rfl⟩
    intro f hf
    by_cases t : e = f
    · subst f; exact inside_self _
    exact pull e he f hf t (hclear _ ((edges _).mpr ⟨_,hf,rfl⟩))
  cases two
  · obtain ⟨g,hg⟩ := h
    obtain ⟨e,he,_⟩ := go g hg
    exact ⟨e,he⟩
  · obtain ⟨g,k,hn,hg,hk⟩ := h
    obtain ⟨e,he,rfl⟩ := go g hg
    obtain ⟨f,hf,rfl⟩ := go k hk
    exact ⟨e,f,fun eq => hn (congrArg φ eq),he,hf⟩

theorem swapCut (a b : Word) : CyclicEq (a++b) (b++a) := by
  by_cases h : a.length > 0 ∨ b.length > 0
  · exact ⟨_,rotPos_append_swap _ _ h⟩
  have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
  have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
  subst a b
  exact cyclicEq_refl _

theorem pair_bounds {q : Word} (hp : IsPetalWord q) (e : Edge) (he : e ∈ pairsAtZero q) :
    e.1 < q.length ∧ e.2 < q.length := by
  obtain ⟨hx,hy⟩ := mem_pairsAtZero_mem (u:=e.1) (v:=e.2) he
  exact ⟨hp.mem_lt hx,hp.mem_lt hy⟩

private theorem mod_inc (N u : Nat) (hu : u < N) :
    (u+1)%N = if u+1=N then 0 else u+1 := by
  split
  · rename_i h; rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem turn_pull {p : Word} (hp : IsPetalWord p) {two : Bool}
    (h : hasAtCut two (rotHeight p)) : hasAtCut two p := by
  obtain ⟨_,⟨i,rfl⟩,h⟩ := h
  rw [← rotHeight_rotPos] at h
  refine ⟨_,⟨i,rfl⟩,?_⟩
  have hq := hp.rotPos i
  generalize rotPos i p = q at hq h ⊢
  let φ : Edge → Edge := fun e => ((e.1+1)%q.length,(e.2+1)%q.length)
  refine quota_pull φ (fun f => ?_) ?_ h
  · rw [rotHeight,pairsAtZero_map,List.mem_map]
  intro e he f hf hn g
  obtain ⟨a,b⟩ := pair_bounds hq e he
  obtain ⟨c,d⟩ := pair_bounds hq f hf
  have distinct := disjoint_word hq e he f hf hn
  simp only [apart,inside,side,decide_eq_decide,φ,mod_inc _ _ a,mod_inc _ _ b,
    mod_inc _ _ c,mod_inc _ _ d] at distinct g ⊢
  split at g <;> split at g <;> split at g <;> split at g <;> omega

private theorem flip_pull {p : Word} (hp : IsPetalWord p) {two : Bool}
    (h : hasAtCut two (symWord p)) : hasAtCut two p := by
  obtain ⟨q,hc,h⟩ := h
  obtain ⟨k,rfl⟩ := hc
  have hpre := symWord_rotPos k (symWord p)
  rw [symWord_symWord p (fun _ hx => hp.mem_lt hx)] at hpre
  have hq := hp.symWord.rotPos k
  generalize rotPos k (symWord p) = q at hq hpre h
  match q with
  | [] => have := hq.2.1; simp at this
  | z::t =>
    let N := (z::t).length
    let F := fun a => N-1-a
    have hv : CyclicEq p (F z::(t.reverse.map F)) := by
      refine cyclicEq_trans (cyclicEq_symm hpre) ?_
      simpa [symWord,F,N] using swapCut (t.reverse.map F) [F z]
    have hvp : IsPetalWord (F z::(t.reverse.map F)) := by
      obtain ⟨i,r⟩ := hv; rw [← r]; exact hp.rotPos i
    refine ⟨_,hv,?_⟩
    let φ : Edge → Edge := fun e => (F e.2,F e.1)
    refine quota_pull φ ?_ ?_ h
    · intro f
      have ht : t.length % 2 = 0 := by have := hq.1; simp only [List.length_cons] at this; omega
      have invol (a : Nat) (ha : a < (z::t).length) : F (F a) = a := by
        simp only [F,N]; omega
      rw [pairsAtZero,pairsAtZero,pairsAdj_reverse_map _ ht]
      simp only [List.mem_map,List.mem_reverse]
      constructor
      · intro hf
        obtain ⟨a,b⟩ := pair_bounds hq f hf
        exact ⟨_,⟨f,hf,rfl⟩,by simp [φ,invol f.1 a,invol f.2 b]⟩
      · rintro ⟨_,⟨e,he,rfl⟩,rfl⟩
        obtain ⟨a,b⟩ := pair_bounds hq e he
        simpa [φ,invol e.1 a,invol e.2 b] using he
    · intro e he f hf _ g
      have a := pair_bounds hvp e he
      have b := pair_bounds hvp f hf
      simp only [inside,side,decide_eq_decide,φ,F,N,List.length_cons,List.length_map,
        List.length_reverse] at a b g ⊢
      omega

theorem recut_pull {p q : Word} (hp : IsPetalWord p) (hs : Recut p q) {two : Bool}
    (h : hasAtCut two q) : hasAtCut two p := by
  induction hs with
  | refl => exact h
  | cut _ c ih =>
    obtain ⟨w,hw,hw'⟩ := h
    exact ih ⟨w,cyclicEq_trans c hw,hw'⟩
  | turn hq ih => exact ih (turn_pull (hq.petal hp) h)
  | flip hq ih => exact ih (flip_pull (hq.petal hp) h)

end HardPetal.Chords
#print axioms HardPetal.Chords.two_of_exchange
#print axioms HardPetal.Chords.recut_pull

