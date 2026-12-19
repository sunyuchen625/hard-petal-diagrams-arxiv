import Proofs
import HardPetal.OmegaRigidity
import HardPetal.OmegaSpectrum
import HardPetal.Lemma21

namespace PetalSmall
open HardPetal HardPetal.Omega

private def blocked (q : Word) : Bool := !hasTMinusHeadB q && !hasXMoveAtZeroB q
private theorem blocked_iff (p : Word) :
    blocked p=true ↔ ∀q, (¬TMinusAtHead p q) ∧ (¬XMoveAtZero p q) := by
  have del : hasTMinusHeadB p=false ↔ ∀q, ¬TMinusAtHead p q := by
    refine ⟨fun h q g => not_TMinusAtHead_of_false h ⟨q,g⟩, ?_⟩
    intro h
    rcases p with _|⟨a,_|⟨b,rest⟩⟩
    · rfl
    · rfl
    · simp only [hasTMinusHeadB,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
      have H : ¬(a+1=b ∨ b+1=a) := fun eq=>h _ ⟨a,b,rest,rfl,eq,rfl⟩
      omega
  simp only [blocked,Bool.and_eq_true,Bool.not_eq_true',del,excludes]
  exact ⟨fun ⟨d,e⟩ q=>⟨d q,e q⟩,fun h=>⟨fun q=>(h q).1,fun q=>(h q).2⟩⟩

def orbitBlocked (p : Word) : Bool :=
  (List.range p.length).all fun r=>
    (List.range p.length).all fun s=>
      blocked (orbitWord p r s false) && blocked (orbitWord p r s true)

private theorem reduceCut (p : Word) (r s : ℕ) (rev : Bool) :
    orbitWord p r (s%p.length) rev=orbitWord p r s rev := by
  let w:=p.map (spin p.length r)
  let z:=if rev then symWord w else w
  have hz : z.length=p.length := by cases rev <;> simp [z,w,symWord_length]
  change rotPos (s%p.length) z=rotPos s z
  calc
    _ = rotPos (s%z.length) z := by rw [hz]
    _ = _ := rotPos_mod s z

theorem orbitBlocked_iff (p : Word) : orbitBlocked p=true ↔ Rigid p := by
  simp only [orbitBlocked,List.all_eq_true,List.mem_range,Bool.and_eq_true,blocked_iff]
  constructor
  · rintro h _ ⟨r,s,rev,hr,rfl⟩ q
    rw [←reduceCut p r s rev]
    have g:=h r hr (s%p.length) (Nat.mod_lt _ (by omega))
    cases rev
    · exact g.1 q
    · exact g.2 q
  · intro h r hr s _
    exact ⟨fun q=>h _ ⟨r,s,false,hr,rfl⟩ q,fun q=>h _ ⟨r,s,true,hr,rfl⟩ q⟩

theorem rigidCard (n : ℕ) :
    Nat.card {p : Word // p∈words n ∧ Rigid p} = ((words n).filter orbitBlocked).length := by
  classical
  let S := ((words n).filter orbitBlocked).toFinset
  have mem (p : Word) : p∈S ↔ p∈words n ∧ Rigid p := by simp [S,orbitBlocked_iff]
  let e : {p : Word // p∈words n ∧ Rigid p} ≃ S :=
    ⟨fun p=>⟨p.val,(mem _).mpr p.property⟩,fun p=>⟨p.val,(mem _).mp p.property⟩,fun _=>rfl,fun _=>rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_of_nodup ((wordsDistinct n).filter _)

private theorem on_circle {x y n : ℕ} (h : x < n) (g : y < n) : (x+1)%n = y ↔ Suc n x y := by
  unfold Suc
  by_cases le : x+1<n
  · rw [Nat.mod_eq_of_lt le]; omega
  · rw [show x+1=n by omega,Nat.mod_self]; omega

theorem gapFree_iff {p : Word} (hp : IsPetalWord p) :
    gapFree p = true ↔ ¬HasModUnitGap p := by
  have len : (adjPairs p).length=p.length := by simp [adjPairs]
  have atEdge {i : ℕ} (h : i < (adjPairs p).length) :
      (adjPairs p)[i] = (p[i]!, p[(i+1)%p.length]!) := by
    have hi : i < p.length := by omega
    unfold adjPairs at h ⊢
    rw [List.getElem_zip,rotPos_getElem (by omega),getElem!_pos _ i hi,
      getElem!_pos p _ (Nat.mod_lt _ (by omega))]
  have test {i : ℕ} (h : i < (adjPairs p).length) :
      (let (u,v) := (adjPairs p)[i]
       !((u+1)%p.length==v || (v+1)%p.length==u)) = true ↔
      ¬(Suc p.length p[i]! p[(i+1)%p.length]! ∨ Suc p.length p[(i+1)%p.length]! p[i]!) := by
    have a : p[i]! < p.length := by
      rw [getElem!_pos p i (by omega)]; exact hp.getElem_lt _ _
    have b : p[(i+1)%p.length]! < p.length := by
      rw [getElem!_pos p _ (Nat.mod_lt _ (by omega))]; exact hp.getElem_lt _ _
    rw [atEdge h,←on_circle a b,←on_circle b a]
    simp
  rw [gapFree,List.all_eq_true]
  constructor
  · rintro hg ⟨j,hj,he⟩
    have h : j < (adjPairs p).length := by omega
    exact ((test h).mp (hg _ (List.getElem_mem h))) he
  · intro hg uv huv
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp huv
    exact (test h).mpr (fun he => hg ⟨i,by omega,he⟩)

private theorem shifted {p : Word} (hp : IsPetalWord p) {r : ℕ} (hr : r<p.length) :
    p.map (spin p.length r) = p.map (fun z => (z+r)%p.length) := by
  apply List.map_congr_left
  intro x hx
  have := hp.mem_lt hx
  unfold spin
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem noX_iff {p : Word} (hp : IsPetalWord p) :
    noExchange p=true ↔ ∀q, InDihedralOrbit p q → ∀z, ¬XMoveAtZero q z := by
  rw [noExchange_iff]
  constructor
  · rintro h _ ⟨r,s,rev,hr,rfl⟩
    rw [←reduceCut p r s rev]
    have g := h r hr (s%p.length) (Nat.mod_lt _ (by omega))
    unfold orbitWord; rw [shifted hp hr]
    cases rev
    · exact g.1
    · exact g.2
  · intro h r hr s _
    have u := h _ ⟨r,s,false,hr,rfl⟩
    have v := h _ ⟨r,s,true,hr,rfl⟩
    unfold orbitWord at u v
    rw [shifted hp hr] at u v
    exact ⟨u,v⟩

/-- The two enumerators agree on every admissible word of length at least three. -/
theorem filters_eq {p : Word} (hp : IsPetalWord p) (hn : 3≤p.length) :
    orbitBlocked p = (noExchange p && gapFree p) := by
  apply Bool.eq_iff_iff.mpr
  rw [orbitBlocked_iff,Bool.and_eq_true,noX_iff hp,gapFree_iff hp,←orbit_admits_deletion_iff hp hn]
  constructor
  · exact fun h => ⟨fun q hq z => (h q hq z).2,fun ⟨q,z,hq,e⟩ => (h q hq z).1 e⟩
  · exact fun ⟨x,d⟩ q hq z => ⟨fun e => d ⟨q,z,hq,e⟩,x q hq z⟩

theorem rigid_eq_tally {n : ℕ} (he : n%2=0) (hn : 2≤n) :
    Nat.card {p : Word // p∈words n ∧ Rigid p} = (tally n).2.2 := by
  rw [rigidCard]
  change _ = (((words n).filter gapFree).filter noExchange).length
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro p h
  obtain ⟨q,rfl,g⟩ := (enumerates p n).mp h
  have len : (0::q).length = n+1 := by simp [g.length_eq]
  apply filters_eq _ (by omega)
  apply IsPetalWord.of_perm_range (by omega) (by omega)
  rw [len,List.range_succ_eq_map]
  exact g.cons 0

theorem rigidSmall : Nat.card {p : Word // p∈words 4 ∧ Rigid p}=2 ∧
    Nat.card {p : Word // p∈words 6 ∧ Rigid p}=46 ∧
    Nat.card {p : Word // p∈words 8 ∧ Rigid p}=2530 := by
  rw [rigid_eq_tally (n:=4) (by decide) (by decide),rigid_eq_tally (n:=6) (by decide) (by decide),
    rigid_eq_tally (n:=8) (by decide) (by decide),counts5,counts7,counts9]
  exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 10000000 in
theorem all_hosts_rigid {N : ℕ} (hn : 9 ≤ N) (ho : N%2=1) : Rigid (word N) := by
  by_cases h9 : N=9
  · subst N; apply (orbitBlocked_iff _).mp; decide +kernel
  by_cases h11 : N=11
  · subst N; apply (orbitBlocked_iff _).mp; decide +kernel
  by_cases h15 : N=15
  · subst N; apply (orbitBlocked_iff _).mp; decide +kernel
  simp only [word,h9,h11,h15,↓reduceIte]
  split
  · apply plus_rigid; omega
  · apply minus_rigid; omega

end PetalSmall
#print axioms PetalSmall.orbitBlocked_iff
#print axioms PetalSmall.filters_eq
#print axioms PetalSmall.rigid_eq_tally
#print axioms PetalSmall.rigidSmall
#print axioms PetalSmall.all_hosts_rigid
