import HardPetal.OmegaSpectrum

/-! Exceptional residue lists, exhaustive candidates and every entry of
the five-row display at the end of Section S2. The rigidity proof uses
a separate test on the full orbit (see RigidCounts). -/
namespace HardPetal.Omega

private def E (N : Nat) := wordEdge N (fun i => (word N)[i]?.getD N)

private def repeated (N : Nat) :=
  let sums := (List.range N).map fun i => ((E N i).1 + (E N i).2) % N
  (List.range N).filter fun s => sums.count s ≥ 2

private def candidates (N : Nat) : List (Nat × Nat) :=
  ((List.range N).flatMap fun u => (List.range N).map fun v => (u,v)).filter
    fun p => @decide (p.1 < p.2 ∧ Candidate N (E N p.1) (E N p.2))
      (by unfold Candidate Suc; infer_instance)

theorem exceptional_sums :
    repeated 9 = [2,8] ∧ repeated 11 = [0,8,10] ∧ repeated 15 = [7,8,9,11] := by
  decide +kernel

theorem exceptional_candidates :
    candidates 9 = [(0,3),(3,6)] ∧ candidates 11 = [(2,10),(3,9)] ∧
    candidates 15 = [(4,10)] := by
  decide +kernel

/-- Check both distinguished pairs, the even arc, and the forced
separating edge. Also enumerate every basepoint admitting both edges. -/
private def row (N u v a b s len t c d : Nat) : Bool :=
  let outer := fun i => samePair (E N i).1 (E N i).2 a ((b+1)%N)
  let inner := fun i => samePair (E N i).1 (E N i).2 ((a+1)%N) b
  let start := if (v-u)%2 = 0 then u+2 else v+2
  let stop := if (v-u)%2 = 0 then v else u+N
  let paired := fun base j => (j+N-base)%N%2 == 1
  let bases := (List.range N).filter fun i => paired i u && paired i v
  let inside := fun x => decide (a+1 < x ∧ x < b)
  (word N).length == N && a+1 < b && b < N &&
    ((outer u && inner v) || (outer v && inner u)) &&
    s == start%N && len == stop-start && len%2 == 0 &&
    t < N && (t+N-s)%N%2 == 0 && (t+N-s)%N+2 ≤ len &&
    !bases.isEmpty && bases.all (fun i => paired i t) &&
    E N t == (c,d) && inside c != inside d

theorem exceptional_blockers :
    row 9 0 3 2 8 5 4 5 1 7 = true ∧
    row 9 3 6 3 7 8 4 8 6 0 = true ∧
    row 11 2 10 0 7 4 6 6 10 2 = true ∧
    row 11 3 9 3 7 5 4 5 6 10 = true ∧
    row 15 4 10 3 7 6 4 6 6 14 = true := by decide +kernel

end HardPetal.Omega

#print axioms HardPetal.Omega.exceptional_sums
#print axioms HardPetal.Omega.exceptional_candidates
#print axioms HardPetal.Omega.exceptional_blockers
