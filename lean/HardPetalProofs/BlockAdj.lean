import BlockPath

/-! Traversal adjacencies at both ends of a substituted block. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

def first (l : Word) (i : Nat) := ∃ t, l=i::t
def last (l : Word) (i : Nat) := ∃ t, l=t++[i]
def endPt (l : Word) (i : Nat) := first l i ∨ last l i
def line (l : Word) (i j : Nat) := ∃ s t, l=s++i::j::t
def edge (l : Word) (i j : Nat) := ∃ t, CyclicEq l (i::j::t)
def near (l : Word) (i j : Nat) := edge l i j ∨ edge l j i
def adj (N x y : Nat) := Suc N x y ∨ Suc N y x
def Free (p : Word) := ∀ x y, near p x y → adj p.length x y → False

theorem line.edge (h : line p x y) : edge p x y := by
  obtain ⟨s,t,rfl⟩ := h
  exact ⟨t++s,swapCut s (x::y::t)⟩

theorem line.map (h : line p x y) (f : Nat → Nat) : line (p.map f) (f x) (f y) := by
  obtain ⟨s,t,rfl⟩ := h
  exact ⟨s.map f,t.map f,by simp⟩

theorem line.prepend (h : line p x y) (q : Word) : line (q++p) x y := by
  obtain ⟨s,t,rfl⟩ := h
  exact ⟨q++s,t,by simp⟩

theorem seam (h : first p x) (g : last p y) (ne : x ≠ y) : edge p y x := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,e⟩ := g
  cases v with
  | nil => simp at e; exact (ne e.1).elim
  | cons z v =>
    simp only [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨v,swapCut (x::v) [y]⟩

theorem near_of_ends (h : endPt p x) (g : endPt p y) (ne : x ≠ y) : near p x y := by
  rcases h with h|h <;> rcases g with g|g
  · obtain ⟨s,rfl⟩ := h
    obtain ⟨t,e⟩ := g
    exact (ne (List.cons.inj e).1).elim
  · exact .inr (seam h g ne)
  · exact .inl (seam g h ne.symm)
  · obtain ⟨s,rfl⟩ := h
    obtain ⟨t,e⟩ := g
    have a := congrArg List.reverse e
    simp at a
    exact (ne a.1).elim

theorem edge.describe (h : edge p x y) : line p x y ∨ last p x ∧ first p y := by
  obtain ⟨t,i,e⟩ := h
  unfold rotPos at e
  split at e
  · contradiction
  · have h := List.take_append_drop (i%p.length) p
    generalize p.take (i%p.length) = a at e h
    generalize p.drop (i%p.length) = b at e h
    subst p
    match b with
    | [] =>
      simp only [List.nil_append] at e
      subst a; exact .inl ⟨[],t,by simp⟩
    | [z] =>
      simp only [List.singleton_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact .inr ⟨⟨_,rfl⟩,⟨t++[z],rfl⟩⟩
    | z::w::s =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl,_⟩ := e
      exact .inl ⟨a,s,rfl⟩

theorem line.split (h : line (p++q) x y) :
    line p x y ∨ line q x y ∨ last p x ∧ first q y := by
  obtain ⟨s,t,e⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨u,_,rfl⟩|⟨u,rfl,h⟩
  · exact .inr (.inl ⟨u,t,rfl⟩)
  match u with
  | [] =>
    simp only [List.nil_append] at h
    exact .inr (.inl ⟨[],t,h.symm⟩)
  | [z] =>
    simp only [List.singleton_append,List.cons.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .inr (.inr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)
  | z::w::v =>
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,rfl,_⟩ := h
    exact .inl ⟨s,v,rfl⟩

theorem edge.split (hp : 0<p.length) (hq : 0<q.length) (h : edge (p++q) x y) :
    line p x y ∨ line q x y ∨ last p x ∧ first q y ∨ last q x ∧ first p y := by
  rcases h.describe with h|⟨h,g⟩
  · exact h.split.imp id (fun e => e.imp id Or.inl)
  right; right; right
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  cases p with
  | nil => contradiction
  | cons r p =>
    simp only [List.cons_append,List.cons.injEq] at hb
    refine ⟨?_,⟨p,by rw [hb.1]⟩⟩
    have ev := congrArg List.reverse ha
    rw [List.reverse_append,List.reverse_append,List.reverse_singleton] at ev
    have hl : q.reverse.length = q.length := by simp
    have hh := List.reverse_reverse q
    generalize q.reverse = z at ev hl hh
    cases z with
    | nil => simp only [List.length_nil] at hl; omega
    | cons i s =>
      simp only [List.cons_append,List.cons.injEq] at ev
      exact ⟨s.reverse,by rw [← hh,ev.1,List.reverse_cons]⟩

theorem line.mem (h : line p x y) : x ∈ p ∧ y ∈ p := by
  obtain ⟨s,t,rfl⟩ := h; simp

theorem endPt.mem (h : endPt p x) : x ∈ p := by
  rcases h with ⟨s,rfl⟩|⟨s,rfl⟩ <;> simp

theorem near.sym (h : near p x y) : near p y x := h.symm

theorem near.split (hp : 0<p.length) (hq : 0<q.length) (h : near (p++q) x y) :
    (line p x y ∨ line p y x) ∨ (line q x y ∨ line q y x) ∨
    endPt p x ∧ endPt q y ∨ endPt q x ∧ endPt p y := by
  rcases h with h|h
  · rcases edge.split hp hq h with v|v|⟨w,t⟩|⟨w,t⟩
    · exact .inl (.inl v)
    · exact .inr (.inl (.inl v))
    · exact .inr (.inr (.inl ⟨.inr w,.inl t⟩))
    · exact .inr (.inr (.inr ⟨.inr w,.inl t⟩))
  · rcases edge.split hp hq h with v|v|⟨w,t⟩|⟨w,t⟩
    · exact .inl (.inr v)
    · exact .inr (.inl (.inr v))
    · exact .inr (.inr (.inr ⟨.inl t,.inr w⟩))
    · exact .inr (.inr (.inl ⟨.inl t,.inr w⟩))

theorem line_pair {l : Word} (h : (x,y) ∈ pairsAdj l) : line l x y := by
  match l with
  | [] | [_] => contradiction
  | a::b::t =>
    simp only [pairsAdj,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|g
    · exact ⟨[],t,rfl⟩
    exact (line_pair g).prepend [a,b]

theorem near_pair (h : CyclicEq p q) (t : joins (pairsAtZero q) x y) :
    near p x y := by
  cases q with
  | nil => simp [joins,pairsAtZero] at t
  | cons a l =>
    rcases t with v|v
    · obtain ⟨s,g⟩ := ((line_pair (l:=l) v).prepend [a]).edge
      exact .inl ⟨s,cyclicEq_trans h g⟩
    · obtain ⟨s,g⟩ := ((line_pair (l:=l) v).prepend [a]).edge
      exact .inr ⟨s,cyclicEq_trans h g⟩

theorem traversal (hp : IsPetalWord p) (fr : Frame p.length a b c d)
    (t : test p a b c d) : near p a d ∧ near p b c := by
  obtain ⟨w,hc,hh⟩ := t
  have fw := fr
  rw [cyclicEq_length hc] at fw
  obtain ⟨h,g⟩ := arms (cut_petal hp hc) fw.ha fw.hb fw.hc fw.hd fw.ad fw.bc hh
  exact ⟨near_pair hc h,near_pair hc g⟩

theorem delete_edge (hp : IsPetalWord p) (h : edge p x y) (g : adj p.length x y) :
    ∃ u v, Recut p u ∧ TMinusAtHead u v := by
  obtain ⟨l,hl⟩ := h
  have s := cyclicEq_length hl
  have pos : 2 ≤ p.length := by simp only [List.length_cons] at s; omega
  have k : Recut p (x::y::l) := .cut (.refl _) hl
  by_cases e : x+1=y ∨ y+1=x
  · exact ⟨_,_,k,x,y,l,rfl,e,rfl⟩
  have k' := k.turn
  rw [rotated (k.petal hp),←s,List.map_cons,List.map_cons] at k'
  have e' : inc p.length x+1=inc p.length y ∨ inc p.length y+1=inc p.length x := by
    unfold adj Suc at g; unfold inc
    split <;> split <;> omega
  exact ⟨_,_,k',_,_,_,rfl,e',rfl⟩

theorem no_delete_free (hp : IsPetalWord p)
    (h : ∀ u v, Recut p u → TMinusAtHead u v → False) : Free p := by
  intro i j e ht
  rcases e with e|e
  · obtain ⟨u,v,r,m⟩ := delete_edge hp e ht
    exact h u v r m
  · obtain ⟨u,v,r,m⟩ := delete_edge hp e ht.symm
    exact h u v r m

theorem Safe.free (hp : IsPetalWord p) (h : Safe p) : Free p := by
  refine no_delete_free hp ?_
  intro u v r m
  have l := r.length
  have e := tMinusAtHead_length m
  have := h v ((reach_recut r le_rfl).trans
    (.step _ _ _ l.le (.tMinus m) (.refl _ (by omega))))
  omega

theorem rigid_free (hp : IsPetalWord p) (h : Rigid p) : Free p :=
  no_delete_free hp fun u v r => (h u ((recut_iff_orbit hp).mp r) v).1

end HardPetal.Block
#print axioms HardPetal.Block.traversal
#print axioms HardPetal.Block.Safe.free
