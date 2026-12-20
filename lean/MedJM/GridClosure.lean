import GridMirror
import Obstructions

namespace HardPetal.Grid
open Chords

/-- The input of the braid closure construction comes from the grid,
including the number of strands at the cut. -/
def code (p : Word) : Nat × Braid := ((wraps p).length,read p)

theorem raw_code {N s m : Nat} {b : Bool} (g : Shape N s m b) :
    code (stride N s) = (s,power (delta s b) (turns s m b)) := by
  rw [code,g.reading,g.cut.length_eq,List.length_range']

theorem doubling (k : Nat) (hk : 1≤k) :
    code (linearWord (2*k))=(2,List.replicate (2*k+1) (1,true)) ∧
    code (linearWord (2*k+1))=(2,List.replicate (2*k+1) (1,false)) := by
  have x : Shape (2*(2*k)+1) 2 k true := ⟨le_rfl,hk,rfl⟩
  have y : Shape (2*(2*k+1)+1) 2 (k+1) false := ⟨le_rfl,by omega,by simp; omega⟩
  have reduce (b : Bool) (n : Nat) : power (delta 2 b) n=List.replicate n (1,b) := by
    rw [show delta 2 b=[(1,b)] by cases b <;> rfl,power,List.flatten_replicate_singleton]
  constructor
  · exact (raw_code x).trans (congrArg (Prod.mk 2) (reduce true _))
  · have eq := raw_code y
    rw [reduce,show turns 2 (k+1) false=2*k+1 by unfold turns; simp; omega] at eq
    exact eq

/-- The only inputs from knot theory for this reading of the doubling
family. The grid rule applies to arbitrary words and the petal-number
formula is about a standard two-strand closure, independent of the grid. -/
structure Interpretation (K : Type*) where
  kind : Word → K
  closure : Nat × Braid → K
  minimum : K → Nat
  grid : ∀ p, IsPetalWord p → 3≤p.length → kind p=closure (code p)
  two : ∀ k, 1≤k → ∀ b : Bool, minimum (closure (2,List.replicate (2*k+1) (1,b)))=2*k+3

theorem knot_reading {K : Type*} (I : Interpretation K) (k : Nat) (h : 1≤k) :
    I.kind (linearWord (2*k))=I.closure (2,List.replicate (2*k+1) (1,true)) ∧
    I.kind (linearWord (2*k+1))=I.closure (2,List.replicate (2*k+1) (1,false)) ∧
    I.minimum (I.kind (linearWord (2*k)))=2*k+3 ∧
    I.minimum (I.kind (linearWord (2*k+1)))=2*k+3 := by
  obtain ⟨a,b⟩ := doubling k h
  rw [I.grid _ (linearWord_isPetalWord (2*k)) (by rw [linearWord_length]; omega),
    I.grid _ (linearWord_isPetalWord (2*k+1)) (by rw [linearWord_length]; omega),a,b]
  exact ⟨rfl,rfl,I.two k h true,I.two k h false⟩

end HardPetal.Grid
namespace HardPetal.MedJM

variable {p q : Word} {n N H e steps : Nat}

/-- This is the extra input needed to turn an obstruction to reaching
a given length into a positive, finite excess at that length. -/
def Attains (p : Word) (n : Nat) := ∃ B q, q.length=n ∧ ReachableBounded B p q

theorem achieved (h : Attains p n) : ∃ H, HasLeastPeak n p H := by
  classical
  refine ⟨Nat.find h,fun B => ⟨fun path => Nat.find_min' h path,?_⟩⟩
  intro b
  obtain ⟨q,l,r⟩ := Nat.find_spec h
  exact ⟨q,l,r.mono b⟩

theorem hard_if_attains (h : Attains p n) (l : n<p.length)
    (bound : ∀ B q, q.length<p.length → ReachableBounded B p q → p.length+e≤B)
    (pos : 0<e) : ∃ d, e≤d ∧ 0<d ∧ HasExcess n p d := by
  obtain ⟨B,b⟩ := achieved h
  obtain ⟨q,s,r⟩ := (b B).mpr le_rfl
  have cost := bound B q (by omega) r
  refine ⟨B-p.length,by omega,by omega,?_⟩
  rw [HasExcess,show p.length+(B-p.length)=B by omega]; exact b

theorem exact_from_descent (a : Descent p N H steps) (short : q.length<N)
    (path : ReachableBounded H p q) : HasLeastPeak q.length p H := by
  intro B
  refine ⟨?_,fun hb => ⟨q,rfl,path.mono hb⟩⟩
  rintro ⟨u,l,r⟩
  exact (a.2.2.2.1 B).mp ⟨u,r,by omega⟩

theorem theorem12_excess :
    HasExcess 5 (linearWord 3) 2 ∧ HasExcess 7 (linearWord 4) 4 ∧
    HasExcess 7 (linearWord 5) 2 ∧ HasExcess 9 (linearWord 6) 4 ∧
    HasExcess 9 (linearWord 7) 2 := by
  exact ⟨exact_from_descent (theorem12_minus (k:=1) le_rfl) (by decide) trefoil_L7_excess_two.1,
    exact_from_descent (theorem12_plus (k:=2) le_rfl) (by decide) L9_excess_four.1,
    exact_from_descent (theorem12_minus (k:=2) (by decide)) (by decide) L11_excess_two.1,
    exact_from_descent (theorem12_plus (k:=3) (by decide)) (by decide) L13_excess_four.1,
    exact_from_descent (theorem12_minus (k:=3) (by decide)) (by decide) L15_excess_two.1⟩

end HardPetal.MedJM
#print axioms HardPetal.Grid.doubling
#print axioms HardPetal.Grid.knot_reading
#print axioms HardPetal.MedJM.theorem12_excess
