import BlockInflate

/-! The exact ordinary script I X D X, then deletions only.
Changing the traversal starting point is free throughout. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega
variable {p q u v t : Word}

def X (p q : Word) : Prop :=
  ∃ u v, CyclicEq p u ∧ XMoveAtZero u v ∧ CyclicEq v q
def D (p q : Word) : Prop :=
  ∃ u v, CyclicEq p u ∧ TMinusAtHead u v ∧ CyclicEq v q

inductive Down : Word → Word → Prop
  | cut {p q : Word} : CyclicEq p q → Down p q
  | drop {p q : Word} : D p q → Down p q
  | trans {p q r : Word} : Down p q → Down q r → Down p r

def Opening (p q : Word) : Prop :=
  ∃ a b c d e, CyclicEq p a ∧ TPlusStep a b ∧ X b c ∧ D c d ∧ X d e ∧ Down e q

theorem Opening.finish (first : Opening p q) (tail : Down q v) : Opening p v := by
  obtain ⟨a,b,c,d,e,g,h,i,j,w,k⟩ := first
  exact ⟨a,b,c,d,e,g,h,i,j,w,k.trans tail⟩

theorem Opening.start (first : Opening p q) (r : CyclicEq u p) : Opening u q := by
  obtain ⟨a,b,c,d,e,g,h,i,j,w,k⟩ := first
  exact ⟨a,b,c,d,e,cyclicEq_trans r g,h,i,j,w,k⟩

theorem Down.rebase (p q : Word) : Down (p++q) (q++p) := .cut (swapCut p q)

def dec (m x : Nat) := if x < m then x else x-2

theorem erase (a b : Word) (x y : Nat) (unit : x+1=y ∨ y+1=x) :
    D (a++[x,y]++b) ((a++b).map (dec (min x y))) := by
  let f := dec (min x y)
  have h := swapCut a ([x,y]++b)
  have c := swapCut (b.map f) (a.map f)
  refine ⟨x::y::(b++a),(b++a).map f,?_,⟨x,y,b++a,rfl,unit,rfl⟩,?_⟩
  · simpa [List.append_assoc] using h
  · simpa [f] using c

theorem delete (a b : Word) (x y : Nat) (unit : x+1=y ∨ y+1=x) :
    Down (a++[x,y]++b) ((a++b).map (dec (min x y))) := .drop (erase a b x y unit)

theorem shortX (m : Nat) (l r : Word)
    (len : (r++l).length%2=0) (hi : m+4<(r++l).length+1)
    (off : m+2∉r++l)
    (out : ∃ e∈pairsAdj (r++l),samePair e.1 e.2 m (m+4))
    (inn : ∃ e∈pairsAdj (r++l),samePair e.1 e.2 (m+1) (m+3)) :
    X (l++(m+2)::r) ((l++(m+2)::r).map (swapMW m (m+3))) := by
  let t := (m+2)::(r++l)
  have e : XMoveAtZero t (t.map (swapMW m (m+3))) := by
    refine ⟨by unfold t; rw [List.length_cons]; omega,
      by unfold t; rw [List.length_cons]; omega,m,m+3,by omega,hi,out,inn,?_,rfl⟩
    rintro ⟨x,y⟩ g
    obtain ⟨a,b⟩ := mem_pairsAdj_mem (r++l) x y g
    have both (u : Nat) (h : u∈r++l) : ¬ (m+2≤u ∧ u≤m+2) :=
      fun k => off ((show u=m+2 by omega) ▸ h)
    simp [validOtherPair,← Bool.decide_and,both x a,both y b]
  exact ⟨_,_,swapCut l ((m+2)::r),e,by
    simpa [t] using swapCut (((m+2)::r).map (swapMW m (m+3))) (l.map (swapMW m (m+3)))⟩

end HardPetal.Fixed
#print axioms HardPetal.Fixed.shortX
