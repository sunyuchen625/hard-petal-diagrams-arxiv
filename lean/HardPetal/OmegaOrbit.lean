import HardPetal.OmegaMatching
import HardPetal.GammaSuperRigid

namespace HardPetal.Omega

def InDihedralOrbit (p q : Word) : Prop :=
  ∃ r s rev, r < p.length ∧ orbitWord p r s rev = q

theorem orbit_self {p : Word} (hp : IsPetalWord p) : InDihedralOrbit p p := by
  refine ⟨0,0,false,hp.2.1,?_⟩
  simp only [orbitWord, Bool.false_eq_true, ↓reduceIte, rotPos_zero]
  calc
    p.map (spin p.length 0) = p.map id := by
      apply List.map_congr_left
      intro x hx
      simp [spin, hp.mem_lt hx]
    _ = p := List.map_id p

theorem orbit_cyclic {p q t : Word} (h : InDihedralOrbit p q) (hc : CyclicEq q t) :
    InDihedralOrbit p t := by
  obtain ⟨r,s,rev,hr,rfl⟩ := h
  obtain ⟨j,rfl⟩ := hc
  exact ⟨r,j+s,rev,hr,(rotPos_add _ _ _).symm⟩

private theorem succ_mod {N x : Nat} (hx : x < N) :
    (x+1)%N = (if x+1=N then 0 else x+1) := by
  split
  · next h => rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem spin_next {N r x : Nat} (hr : r < N) (hx : x < N) :
    (spin N r x + 1) % N = spin N (if r+1=N then 0 else r+1) x := by
  rw [succ_mod (spin_lt hr hx)]
  unfold spin
  repeat' first | split | omega

private theorem spin_prev {N r x : Nat} (hr : r < N) (hx : x < N) :
    (N-1-spin N r x + 1) % N = N-1-spin N (if r=0 then N-1 else r-1) x := by
  rw [succ_mod (by omega : N-1-spin N r x < N)]
  unfold spin
  repeat' first | split | omega

theorem orbit_rot {p q : Word} (hp : IsPetalWord p) (h : InDihedralOrbit p q) :
    InDihedralOrbit p (rotHeight q) := by
  obtain ⟨r,s,rev,hr,rfl⟩ := h
  cases rev
  · refine ⟨if r+1=p.length then 0 else r+1, s, false, by split <;> omega, ?_⟩
    simp only [orbitWord, Bool.false_eq_true, ↓reduceIte, rotHeight_rotPos]
    apply congrArg (rotPos s)
    simp only [rotHeight, List.length_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    exact (spin_next hr (hp.mem_lt hx)).symm
  · refine ⟨if r=0 then p.length-1 else r-1, s, true, by split <;> omega, ?_⟩
    simp only [orbitWord, ↓reduceIte, rotHeight_rotPos]
    apply congrArg (rotPos s)
    simp only [rotHeight, symWord, List.length_map, List.length_reverse,
      List.map_reverse, List.map_map]
    apply congrArg List.reverse
    apply List.map_congr_left
    intro x hx
    exact (spin_prev hr (hp.mem_lt hx)).symm

theorem orbit_sym {p q : Word} (hp : IsPetalWord p) (h : InDihedralOrbit p q) :
    InDihedralOrbit p (symWord q) := by
  obtain ⟨r,s,rev,hr,rfl⟩ := h
  let z := p.map (spin p.length r)
  have bound : ∀ x ∈ z, x < z.length := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simpa [z] using spin_lt hr (hp.mem_lt ha)
  cases rev
  · obtain ⟨j,hj⟩ := cyclicEq_symm (symWord_rotPos s z)
    exact ⟨r,j,true,hr,hj⟩
  · obtain ⟨j,hj⟩ := cyclicEq_symm (symWord_rotPos s (symWord z))
    rw [symWord_symWord z bound] at hj
    exact ⟨r,j,false,hr,hj⟩

end HardPetal.Omega
