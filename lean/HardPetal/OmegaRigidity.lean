import HardPetal.OmegaCandidates
import HardPetal.OmegaBlockers
import HardPetal.OmegaPairing
import HardPetal.OmegaOrbit

namespace HardPetal.Omega

/-- Neither a deletion nor an exchange is possible anywhere in the dihedral orbit. -/
def Rigid (p : Word) : Prop :=
  ∀ q, InDihedralOrbit p q → ∀ z, (¬ TMinusAtHead q z) ∧ (¬ XMoveAtZero q z)

private theorem rigid_of_rows {N : Nat} {f : Nat → Nat} {row : Nat → Nat → Prop}
    (hN : 5 ≤ N) (odd : N % 2 = 1) (hf : ∀ j, j < N → f j < N)
    (gap : ∀ j, j < N → ¬ Suc N (wordEdge N f j).1 (wordEdge N f j).2 ∧
                         ¬ Suc N (wordEdge N f j).2 (wordEdge N f j).1)
    (classify : ∀ {u v}, u < v → v < N →
      (Candidate N (wordEdge N f u) (wordEdge N f v) ↔ row u v))
    (block : ∀ {u v}, row u v → ∃ t, BlocksAt N (wordEdge N f) u v t) :
    Rigid ((List.range N).map f) := by
  rintro _ ⟨r,s,rev,hr,rfl⟩ z
  apply orbit_rigid hN odd hf gap _ s r (by simpa using hr) rev z
  intro b r m w u v hb hr hm _ huv hv pu pv dist
  have eu := wordEdge_bounds hf (Nat.lt_trans huv hv)
  have ev := wordEdge_bounds hf hv
  have cand := distinguished_candidate hr eu.1 eu.2 ev.1 ev.2 dist
  exact blocked_of_row odd hb hr hm huv hv (fun _ => wordEdge_bounds hf) pu pv dist
    (block ((classify huv hv).mp cand))

theorem plus_rigid {k : Nat} (hk : 3 ≤ k) : Rigid (plusWord k) :=
  rigid_of_rows (N := 4*k+1) (f := plusHeight k) (row := PlusRow k)
    (by omega) (by omega) (fun _ => plusHeight_lt hk)
    (fun _ => plus_no_gap hk) (plus_candidates hk) (plus_blocker hk)

theorem minus_rigid {k : Nat} (hk : 5 ≤ k) : Rigid (minusWord k) :=
  rigid_of_rows (N := 4*k-1) (f := minusHeight k) (row := MinusRow k)
    (by omega) (by omega) (fun _ => minusHeight_lt hk)
    (fun _ => minus_no_gap hk) (minus_candidates hk) (minus_blocker hk)

/-- At the starting cap, every allowed step from a rigid word stays in its symmetry orbit. -/
theorem Rigid.component {p z : Word} (h : Rigid p) (hp : IsPetalWord p)
    (path : ReachableBounded p.length p z) : InDihedralOrbit p z := by
  apply closed_set_unreachable (InDihedralOrbit p) _ (orbit_self hp) path
  intro q t hq ht step
  cases step with
  | cyclic hc => exact orbit_cyclic hq hc
  | rot => exact orbit_rot hp hq
  | sym => exact orbit_sym hp hq
  | tMinus hd => exact False.elim ((h q hq t).1 hd)
  | xMove hx => exact False.elim ((h q hq t).2 hx)
  | tPlus hi =>
    obtain ⟨j,m,rev,hj,_,rfl⟩ := hi
    rw [tPlusAt_length q j m rev hj] at ht
    obtain ⟨r,s,flip,_,rfl⟩ := hq
    rw [orbitWord_length] at ht
    omega

end HardPetal.Omega
