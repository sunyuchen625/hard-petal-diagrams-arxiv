import ArrayInput

namespace HardPetal.MedJM.Display
open ReturnGrid


open Omega

def E (N : ℕ) := wordEdge N (fun i => (word N)[i]?.getD N)

def endResidues (k : ℕ) :=
  let N := 4*k+1
  let a := E N (4*k-2)
  let b := E N (4*k-1)
  ((a.1+a.2)%N,(b.1+b.2)%N)

theorem last_two :
    [3,4,5,6,7].map endResidues=residues ∧
    [3,4,5,6,7].map (fun k => ((2*k+14)%(4*k+1),(2*k+15)%(4*k+1)))=residues :=
  by decide +kernel

theorem exception_rows :
    ∀ r∈exceptions,
      let u := r.indices.1
      let v := r.indices.2
      let s := r.run.1
      let t := r.forced
      r.size%2=1 ∧ E r.size t=r.values ∧
      s=(if (v-u-2)%2=0 then u+2 else v+2) ∧ s≤t ∧
      Columns.data r.size (E r.size) u v t r.run.2 (t-s) r.ends.1 r.ends.2 := by
  intro r h
  simp [exceptions] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Columns.data,Columns.pair,Separates,Circular] <;>
    repeat' first | (solve | decide +kernel) | constructor

theorem forced {r : ExceptionRow} (h : r∈exceptions) :
    BlocksAt r.size (E r.size) r.indices.1 r.indices.2 r.forced ∧
    (∀ i<r.size, Paired r.size i r.indices.1 → Paired r.size i r.indices.2 →
      Paired r.size i r.forced) := by
  obtain ⟨o,_,_,_,f⟩ := exception_rows r h
  have a := Columns.properties o f
  exact ⟨a.1,a.2.1⟩

theorem no_omissions :
    ∀ n∈[9,11,15], ∀ i j : Fin n,
      (i.val<j.val ∧ Candidate n (E n i.val) (E n j.val)) ↔
      ∃ r∈exceptions, r.size=n ∧ r.indices=(i.val,j.val) := by
  simp only [Candidate,Suc]
  decide +kernel

end HardPetal.MedJM.Display
