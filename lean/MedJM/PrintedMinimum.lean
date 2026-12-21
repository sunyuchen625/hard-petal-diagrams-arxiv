import PrintedData

namespace HardPetal.MedJM.S1
open FigureEight
variable {p q u v : Word} {H B n k : ℕ}

open Space

theorem gamma : Peak gammaWord 1 4 :=
  from_size ((isPetalWordB_true_iff _).mp (by decide)) one
    (Space.path ((isPetalWordB_true_iff _).mp (by decide)) gamma_reduces) rfl
    gamma_insertion_excess_chain.1

theorem adams : Peak adams11Word 1 2 := by
  have h := (isPetalWordB_true_iff adams11Word).mp (by decide)
  obtain ⟨r,t⟩ := adams11_excess_two
  exact from_size h one (Space.path h r) rfl
    (HasLeastPeak.of_odd_cap (B:=11) (by decide) h rfl r
      (fun v m => t _ (by omega)))

theorem peaks (z : Line) (h : z∈printed) :
    Peak z.p z.q.length (z.H-z.p.length) ∧ z.p.length≤z.H := by
  have t := (records z h).2.1.sound.1
  refine ⟨?_,t⟩
  obtain ⟨a,b,c,d,e⟩ := doubling
  simp only [printed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gamma
  · exact figure_eight.1
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact (Space.omega (N:=9) (by decide) (by decide)).2.2.2.1
  · exact (Space.omega (N:=11) (by decide) (by decide)).2.2.2.1
  · exact (Space.omega (N:=13) (by decide) (by decide)).2.2.2.1
  · exact (Space.omega (N:=15) (by decide) (by decide)).2.2.2.1
  · exact adams

/-- Read the actual printed sequence. The cap is exact among all
paths to any minimum, even if the endpoint is allowed to vary. -/
theorem optimal (z : Line) (h : z∈printed) :
    Record z.H z.p z.steps z.q z.H z.k ∧
    ReachableWithInsertions z.H z.k z.p z.q ∧ Least z.q ∧
    (∀ B, ReachableBounded B z.p z.q ↔ z.H≤B) ∧
    (∀ B, reaches z.p B ↔ z.H≤B) := by
  obtain ⟨g,r,x,a⟩ := records z h
  obtain ⟨⟨_,l,_,k⟩,v⟩ := peaks z h
  have m : Least z.q :=
    ⟨x.bounded.preserves_isPetalWord g,l.pass a.symm⟩
  have d (B) : reaches z.p B ↔ z.H≤B := by
    rw [←show z.p.length+(z.H-z.p.length)=z.H from Nat.add_sub_of_le v]
    exact k B
  exact ⟨r,x,m,fun B => ⟨fun p => (d B).mp ⟨z.q,m,p⟩,x.bounded.mono⟩,d⟩

end HardPetal.MedJM.S1
