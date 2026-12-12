import Proofs
import HardPetal.OmegaRigidity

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

theorem rigidSmall : Nat.card {p : Word // p∈words 4 ∧ Rigid p}=2 ∧
    Nat.card {p : Word // p∈words 6 ∧ Rigid p}=46 ∧
    Nat.card {p : Word // p∈words 8 ∧ Rigid p}=2530 := by
  simp only [rigidCard]
  native_decide

end PetalSmall
#print axioms PetalSmall.orbitBlocked_iff
#print axioms PetalSmall.rigidSmall
