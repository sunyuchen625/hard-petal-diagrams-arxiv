import ShieldIterate

/-! Theorem 1.5. The prescribed word need not be minimal. The upper
bound uses Plain. Only the lower bound allows the larger move system.
HasExcess is relative to a specified target length. Identifying that
length with a knot invariant requires a minimal diagram. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {p q v : Word} {N : Nat}

theorem rigid (hp : IsPetalWord p) (ht : 1 ∉ tests p) : Rigid p := by
  have excluded : ¬someChord p := fun h => ht ((tests_iff hp.1).mpr h)
  intro q orb u
  have c := (recut_iff_orbit hp).mpr orb
  have hq := c.petal hp
  have out : ¬someChord q := by
    intro h
    exact excluded ((hasAtCut_one _).mp (recut_pull hp c ((hasAtCut_one _).mpr h)))
  refine ⟨fun e => out (unit_chord hq e),?_⟩
  intro e
  obtain ⟨a,_,_,ha,_⟩ := two_of_exchange hq e
  exact out ⟨_,cyclicEq_refl _,(single_iff _).mp ⟨a,ha⟩⟩

def four (p : Word) (N : Nat) : Prop :=
  ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ 1 ∉ tests w ∧ Rigid w ∧
    (∀ B u, u.length<N → ReachableBounded B w u → N+4≤B) ∧
    Plain (N+4) w p ∧ HasExcess p.length w 4 ∧
    (∀ B k u, u.length<N → ReachableWithInsertions B k w u → 2≤k)

theorem cover_bound (hp : IsPetalWord p) (b : below p v) (c : covers p v)
    (pos : 0<v.length) (hn : p.length+8*v.length≤N) (o : N%2=1) : four p N := by
  obtain ⟨w,hw,lw,clear,path⟩ := from_cover hp c b pos hn o
  have ht := cleared clear
  have h : 5≤w.length := by omega
  refine ⟨w,hw,lw,ht,rigid hw ht,?_,path,?_,?_⟩
  · intro B u small g
    have := first_peak hw h ht (by omega : u.length<w.length) g
    omega
  · intro B
    constructor
    · rintro ⟨u,lu,g⟩
      exact first_peak hw h ht (by omega : u.length<w.length) g
    · intro e; exact ⟨p,rfl,path.bounded.mono (by omega)⟩
  · intro B k u small g
    have := first_peak hw h ht (by omega : u.length<w.length) g.bounded_by_count
    omega

theorem theorem15 (hp : IsPetalWord p) (hn : 5*p.length+4≤N) (o : N%2=1) :
    four p N := by
  have odd := hp.1
  have l := alt_size p
  exact cover_bound hp (fun _ m => hp.mem_lt (alt_mem m))
    (alt_cover p) (by omega) (by omega) o

/-- Both exact excess values occur at every odd size from nine on.
No diagram of the unknot has fewer than one petal. -/
theorem both_unknot (hn : 9≤N) (o : N%2=1) :
    (∃ w : Word, IsPetalWord w ∧ w.length=N ∧ Rigid w ∧
      ReachableWithInsertions (N+2) 1 w [0] ∧ HasExcess 1 w 2) ∧ four [0] N := by
  have hp : IsPetalWord [0] := (isPetalWordB_true_iff _).mp (by decide)
  have safe : Safe [0] := by
    intro u g
    have s : ∀ {p q : Word}, IsPetalWord p → ReachableBounded 1 p q → IsPetalWord q := by
      intro p q h t
      induction t with
      | refl => exact h
      | step _ _ _ _ e _ ih => exact ih (e.preserves_isPetalWord h)
    exact (s hp g).2.1
  refine ⟨?_,theorem15 hp hn o⟩
  obtain ⟨w,rfl,h,l,_,path,goal,_⟩ := theorem14 hp safe hn o
  refine ⟨_,h,l,?_,path,goal⟩
  rw [carrier,one,show N-[0].length+1=N by simp; omega]
  exact PetalSmall.all_hosts_rigid hn o

end HardPetal.Shield
#print axioms HardPetal.Shield.cover_bound
#print axioms HardPetal.Shield.theorem15
#print axioms HardPetal.Shield.both_unknot
