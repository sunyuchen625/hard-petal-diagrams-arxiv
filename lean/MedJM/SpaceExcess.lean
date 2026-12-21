import SpaceNumber

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}


/-- A bound admits some path to a spherically minimal word. We
take an actual minimum below, without assigning a value to an empty
set of paths. -/
def ReducibleToMinimum (w : Word) := ∃ b, reaches w b

open Classical in
def leastPeak (w : Word) (r : ReducibleToMinimum w) := Nat.find r

def excess (w : Word) (r : ReducibleToMinimum w) := leastPeak w r - w.length

theorem least_peak (r : ReducibleToMinimum w) :
    IsLeast {b | reaches w b} (leastPeak w r) := by
  classical
  exact ⟨Nat.find_spec r,fun _ => Nat.find_min' r⟩

theorem peak_length (r : ReducibleToMinimum w) :
    w.length≤leastPeak w r ∧ w.length+excess w r=leastPeak w r := by
  obtain ⟨_,_,p⟩ := (least_peak r).1
  exact ⟨p.head_le,Nat.add_sub_of_le p.head_le⟩

theorem at_peak (r : ReducibleToMinimum w) (b : ℕ) :
    reaches w b ↔ w.length+excess w r≤b := by
  rw [(peak_length r).2]
  constructor
  · exact fun s => (least_peak r).2 s
  obtain ⟨q,v,t⟩ := (least_peak r).1
  exact fun g => ⟨q,v,t.mono g⟩

theorem odd_cap (v : IsPetalWord w) (h : ReachableBounded b w u) (g : b%2=0) :
    ReachableBounded (b-1) w u := by
  induction h with
  | refl _ l => exact .refl _ (by have := v.1;omega)
  | step _ _ _ l f _ ih =>
    exact .step _ _ _ (by have := v.1;omega) f (ih (f.preserves_isPetalWord v))

theorem even_excess (v : IsPetalWord w) (r : ReducibleToMinimum w) :
    leastPeak w r % 2=1 ∧ excess w r % 2=0 := by
  have l := peak_length r
  have a := v.1
  by_cases g : leastPeak w r%2=0
  · obtain ⟨q,u,t⟩ := (least_peak r).1
    have := (least_peak r).2 (show reaches w (leastPeak w r-1) from ⟨_,u,odd_cap v t g⟩)
    omega
  omega

theorem actual_peak (v : IsPetalWord w) (r : ReducibleToMinimum w) :
    Peak w (petalNumber _ (presented v)) (excess w r) := by
  obtain ⟨q,u,t,e⟩ := (minimum (presented v)).2
  refine ⟨v,?_,⟨q,u,t,e⟩,at_peak r⟩
  rw [←e]
  exact u.2.pass (show related w q from t)

theorem exact_values (v : IsPetalWord w) (r : ReducibleToMinimum w) :
    Peak w n e ↔ petalNumber _ (presented v)=n ∧ excess w r=e := by
  constructor
  · rintro ⟨_,_,⟨u,k,t,g⟩,m⟩
    have a := (at_peak r _).mp ((m _).mpr le_rfl)
    have c := (m _).mp ((at_peak r _).mpr le_rfl)
    exact ⟨((minimal_length _ k.1 t).mp k).symm.trans g,by omega⟩
  rintro ⟨rfl,rfl⟩
  exact actual_peak v r

theorem Peak.reduce (p : Peak w n e) : ReducibleToMinimum w :=
  ⟨_,(p.2.2.2 _).mpr le_rfl⟩

theorem Peak.values (p : Peak w n e) :
    petalNumber _ (presented p.1)=n ∧ leastPeak w p.reduce=w.length+e ∧ excess w p.reduce=e := by
  obtain ⟨u,t⟩ := (exact_values p.1 p.reduce).mp p
  exact ⟨u,by rw [←(peak_length _).2,t],t⟩


theorem blocked_iff (r : ReducibleToMinimum w) :
    Blocked w ↔ 0<excess w r := by
  have m := at_peak r w.length
  constructor
  · intro h
    by_contra! a
    exact h.2 (m.mpr (by omega))
  intro s
  have g : ¬reaches w w.length := fun h => by have := m.mp h;omega
  exact ⟨fun k => g ⟨_,k,.refl _ le_rfl⟩,g⟩

theorem path_to_minimum (v : IsPetalWord w) :
    ReducibleToMinimum w ↔
      ∃ u, IsPetalWord u ∧ Same w u ∧ u.length=petalNumber _ (presented v) := by
  constructor
  · rintro ⟨b,u,k,t⟩
    exact ⟨u,k.1,path_same v t,(minimal_length _ k.1 (path v t)).mp k⟩
  rintro ⟨u,h,g,e⟩
  obtain ⟨b,z⟩ := unbounded g v
  exact ⟨b,u,(minimal_length _ h (sound g)).mpr e,z⟩

/-- Local use of a Reidemeister theorem. No form of this premise
is needed for an explicit path to a known minimum. -/
theorem of_connectivity (h : IsPetalWord w)
    (move : ∀ u, IsPetalWord u → related w u → Same w u) :
    ReducibleToMinimum w := by
  obtain ⟨u,k,t,e⟩ := (minimum (presented h)).2
  exact (path_to_minimum h).mpr ⟨u,k.1,move u k.1 t,e⟩

theorem zero_of_least (h : Least w) :
    ∃ r : ReducibleToMinimum w, excess w r=0 := by
  have m : reaches w w.length := ⟨_,h,.refl _ le_rfl⟩
  let r : ReducibleToMinimum w := ⟨_,m⟩
  exact ⟨r,by have := (at_peak r _).mp m;omega⟩

theorem obstruction_value (v : IsPetalWord w) (r : ReducibleToMinimum w)
    (h : ¬Least w) (g : Omega.Rigid w) :
    2≤excess w r ∧ (5≤w.length → ¬AfterOne w → 4≤excess w r) := by
  obtain ⟨q,k,d⟩ := (least_peak r).1
  have m := path v d
  have y := k.2 _ v m.symm
  have t : q.length<w.length := by
    refine lt_of_le_of_ne y ?_
    intro l
    exact h ⟨v,by rw [←l];exact k.2.pass m⟩
  obtain ⟨i,j⟩ := theorem11 v g t d
  have e := (peak_length r).2
  exact ⟨by omega,fun l a => by have := j l a;omega⟩

end
end HardPetal.Space
