import SpaceShortcuts

namespace HardPetal.MedJM
open Chords Block Omega Shield
variable {p q : Word} {N : ℕ}

open FigureEight

namespace S1

def rows : List Row := [.A,.C,.D,.B,.F,.G,.E]
def list := rows.flatMap Row.members

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem counts :
    list.Nodup ∧ list.length=153 ∧
    (list.filter (fun p => p.length==13)).length=78 ∧
    (list.filter (fun p => p.length==11)).length=66 ∧
    (list.filter (fun p => p.length==9)).length=9 ∧
    (list.all fun p => isPetalWordB p && (p.head? == some 0) &&
      (List.range (p.length+1)).all fun i =>
        ((rotPos i p).head? != some 0 || rotPos i p == p))=true := by
  decide +kernel

theorem table (q : Word) :
    q∈list ↔ q.head?=some 0 ∧ ReachableNonincreasing start q := by
  rw [tableS1_exact_reachable]
  constructor
  · intro h
    have e := List.all_eq_true.mp counts.2.2.2.2.2 _ h
    obtain ⟨r,_,t⟩ := List.mem_flatMap.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    exact ⟨e.1.2,r,q,t,cyclicEq_refl q⟩
  rintro ⟨u,r,p,y,k⟩
  have h : p∈list := List.mem_flatMap.mpr ⟨r,by cases r <;> decide,y⟩
  have e := List.all_eq_true.mp counts.2.2.2.2.2 _ h
  simp only [Bool.and_eq_true] at e
  have c := (cyclicEqB_true_iff p q).mpr k
  simp only [cyclicEqB,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at c
  obtain ⟨i,l,g⟩ := c.2
  have x := List.all_eq_true.mp e.2 i l
  simp [g,u] at x
  exact x.symm ▸ h

end S1

end HardPetal.MedJM
