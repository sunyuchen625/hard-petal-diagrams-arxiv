import AllSizes

/-! Compare the anchored script with the count taken in the full
system. The only increasing step in Opening is the single TPlusStep. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega
variable {p q : Word}

private theorem read_again (e : CyclicEq p q) : ReachableNonincreasing p q :=
  .step (.cyclic e) (cyclicEq_length e).ge (.refl _)

theorem X.nonincreasing (g : X p q) : ReachableNonincreasing p q := by
  obtain ⟨_,_,a,b,c⟩ := g
  exact (read_again a).trans (.step (.xMove b) (xMoveAtZero_length b).le (read_again c))

theorem Down.nonincreasing (h : Down p q) : ReachableNonincreasing p q := by
  induction h with
  | cut a => exact read_again a
  | drop g =>
    obtain ⟨_,_,a,b,c⟩ := g
    have := tMinusAtHead_length b
    exact (read_again a).trans (.step (.tMinus b) (by omega) (read_again c))
  | trans _ _ i j => exact i.trans j

theorem Down.le (h : Down p q) : q.length≤p.length := by
  have r:=h.nonincreasing
  clear h
  induction r with
  | refl => exact le_rfl
  | step _ le _ ih => exact ih.trans le

theorem Opening.count (op : Opening p q) : ReachableWithInsertions (p.length+2) 1 p q := by
  obtain ⟨a,b,c,d,e,s,i,x,m,y,h⟩ := op
  have len : b.length=a.length+2 := by
    obtain ⟨j,k,r,l,_,rfl⟩:=i
    exact tPlusAt_length a j k r l
  have := cyclicEq_length s
  exact .insert (by omega) (read_again s) i (.finish (by omega)
    (x.nonincreasing.trans ((Down.drop m).nonincreasing.trans (y.nonincreasing.trans h.nonincreasing))))

/-- Move counts cannot be inferred just from a peak bound. We count
insertions, exchanges and deletions. Traversal cuts cost zero. -/
inductive Counts : Word → Word → Nat → Nat → Nat → Prop
  | cut {p q : Word} : CyclicEq p q → Counts p q 0 0 0
  | ins {p q : Word} : TPlusStep p q → Counts p q 1 0 0
  | swap {p q : Word} : X p q → Counts p q 0 1 0
  | drop {p q : Word} : D p q → Counts p q 0 0 1
  | trans {p q r : Word} {i j k l s t : Nat} : Counts p q i j k → Counts q r l s t →
      Counts p r (i+l) (j+s) (k+t)

theorem Counts.balance {i j k : Nat} (h : Counts p q i j k) :
    q.length + 2*k = p.length + 2*i := by
  induction h with
  | cut a => have := cyclicEq_length a; omega
  | @ins p q a =>
    obtain ⟨j,k,r,t,_,rfl⟩:=a
    have := tPlusAt_length p j k r t
    omega
  | swap a =>
    obtain ⟨_,_,b,c,d⟩:=a
    have := cyclicEq_length b
    have := cyclicEq_length d
    have := xMoveAtZero_length c
    omega
  | drop a =>
    obtain ⟨_,_,b,c,d⟩:=a
    have := cyclicEq_length b
    have := cyclicEq_length d
    have := tMinusAtHead_length c
    omega
  | trans _ _ i j => omega

theorem Down.counts (h : Down p q) : ∃ k, Counts p q 0 0 k := by
  induction h with
  | cut a => exact ⟨0,.cut a⟩
  | drop a => exact ⟨1,.drop a⟩
  | trans _ _ i j =>
    obtain ⟨k,a⟩:=i
    obtain ⟨l,b⟩:=j
    exact ⟨k+l,a.trans b⟩

theorem Opening.counts (op : Opening p q) :
    Counts p q 1 2 ((p.length+2-q.length)/2) := by
  obtain ⟨a,b,c,d,e,s,i,x,m,y,h⟩ := op
  obtain ⟨k,g⟩:=h.counts
  have u : Counts p q 1 2 (1+k) := (((((Counts.cut s).trans (.ins i)).trans
    (.swap x)).trans (.drop m)).trans (.swap y)).trans g
  rw [show (p.length+2-q.length)/2=1+k by have := u.balance; omega]
  exact u

end HardPetal.Fixed
#print axioms HardPetal.Fixed.Opening.count
#print axioms HardPetal.Fixed.Opening.counts
