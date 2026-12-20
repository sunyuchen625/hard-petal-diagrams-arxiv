import Prescribed
import SevenMoves
import ChordOrbit

/-! Theorem statements 1.1–1.3 in the word calculus, including the
specified move counts on the first descending paths. -/
namespace HardPetal.MedJM
open HardPetal.Block HardPetal.Chords HardPetal.Omega HardPetal.Shield

variable {p q w : Word} {B N a b : Nat}

def AfterOne (p : Word) : Prop :=
  ∃ r u v z, InDihedralOrbit p r ∧ TPlusStep r u ∧ CyclicEq u v ∧ XMoveAtZero v z

theorem after_one (hp : IsPetalWord p) (h : 5 ≤ p.length) :
    AfterOne p ↔ 1 ∈ tests p := by
  constructor
  · rintro ⟨r,u,v,z,g,i,c,x⟩
    exact (tests_iff hp.1).mpr (closure_to_chord hp
      ⟨r,u,v,z,(recut_iff_orbit hp).mpr g,i,.cut (.refl _) c,x⟩)
  · intro ht
    obtain ⟨u,v,z,i,c,x⟩ := chord_to_direct hp h ((tests_iff hp.1).mp ht)
    exact ⟨p,u,v,z,orbit_self hp,i,c,x⟩

theorem theorem11 (hp : IsPetalWord p) (h : Rigid p) (l : q.length < p.length)
    (path : ReachableBounded B p q) :
    p.length + 2 ≤ B ∧ (5 ≤ p.length → ¬AfterOne p → p.length + 4 ≤ B) := by
  have s : Safe p := by
    intro v r
    obtain ⟨_,_,_,_,rfl⟩ := h.component hp r
    rw [orbitWord_length]
  exact ⟨s.cost hp l path, fun hn g =>
    first_peak hp hn (fun t => g ((after_one hp hn).mpr t)) l path⟩

theorem linear_rotation {n : Nat} (h : Recut (linearWord n) p) :
    CyclicEq (linearWord n) p := by
  induction h with
  | refl => exact cyclicEq_refl _
  | cut _ c ih => exact cyclicEq_trans ih c
  | turn _ ih =>
    obtain ⟨k,rfl⟩ := ih
    rw [rotHeight_rotPos, rotHeight_linearWord, rotPos_add]
    exact ⟨_,rfl⟩
  | flip _ ih =>
    obtain ⟨k,rfl⟩ := ih
    have e := symWord_rotPos k (linearWord n)
    rw [symWord_linearWord] at e
    exact cyclicEq_trans ⟨n+1,rfl⟩ (cyclicEq_symm e)

theorem theorem12_rigid (n : Nat) (hn : 2 ≤ n) : Rigid (linearWord n) := by
  intro u h v
  obtain ⟨k,rfl⟩ := linear_rotation ((recut_iff_orbit (linearWord_isPetalWord n)).mpr h)
  exact ⟨linearWord_no_TMinus n hn k,linearWord_no_XMove n hn k⟩

/-- Count only ordinary moves. In particular there is no constructor
for changing the height origin or for simultaneous reflection. -/
inductive Script (B : Nat) : Word → Word → Nat → Prop
  | cut {p q : Word} : p.length ≤ B → CyclicEq p q → Script B p q 0
  | ins {p q : Word} : p.length ≤ B → q.length ≤ B → TPlusStep p q → Script B p q 1
  | ex {p q : Word} : p.length ≤ B → XMoveAtZero p q → Script B p q 1
  | del {p q : Word} : p.length ≤ B → TMinusAtHead p q → Script B p q 1
  | join {p q r : Word} {a b : Nat} :
      Script B p q a → Script B q r b → Script B p r (a+b)

theorem Script.plain (r : Script B p q a) : Plain B p q := by
  induction r with
  | cut h c => exact Shield.cut c h
  | ins h l i => exact .cons h (.insert i) (.refl _ l)
  | ex h x => exact .cons h (.exchange x) (.refl _ ((xMoveAtZero_length x).le.trans h))
  | del h d =>
    have := tMinusAtHead_length d
    exact .cons h (.delete d) (.refl _ (by omega))
  | join _ _ i j => exact i.trans j

theorem script_delete (h : p.length ≤ B) (e : PetalDescent.DeleteCyclic p q) :
    Script B p q 1 := by
  obtain ⟨r,s,g,d,c⟩ := e
  have := cyclicEq_length g
  have := tMinusAtHead_length d
  exact (Script.cut h g).join ((Script.del (by omega) d).join (.cut (by omega) c))

def Descent (p : Word) (N H steps : Nat) : Prop :=
  IsPetalWord p ∧ p.length = N ∧ Rigid p ∧
  (∀ B, (∃ q : Word, ReachableBounded B p q ∧ q.length<N) ↔ H ≤ B) ∧
  ∃ q, Script H p q steps ∧ q.length+2=N

theorem theorem12_plus {k : Nat} (h : 2≤k) :
    Descent (linearWord (2*k)) (4*k+1) (4*k+5) 7 := by
  refine ⟨linearWord_isPetalWord _, by simp; omega, theorem12_rigid _ (by omega),
    fun _ => PetalDescent.Seven.firstDecreaseIff h, ?_⟩
  let j := k-2
  obtain ⟨p,q,r,s,u,v,w,x,y,i,c,i',c',ex,c'',ex',d,f,g,
    lp,lq,lr,ls,lu,lv,lw,lx,ly,lz⟩ := PetalDescent.Seven.sevenMoves j
  rw [show 2*k=2*j+4 by omega]
  refine ⟨PetalDescent.Seven.endpoint j,?_,by omega⟩
  have h₀ : (linearWord (2*j+4)).length ≤ 4*k+5 := by rw [linearWord_length]; omega
  exact (((((((((Script.ins h₀ (by omega) i).join (.cut (by omega) c)).join
    (.ins (by omega) (by omega) i')).join (.cut (by omega) c')).join
    (.ex (by omega) ex)).join (.cut (by omega) c'')).join (.ex (by omega) ex')).join
    (script_delete (by omega) d)).join (script_delete (by omega) f)).join (script_delete (by omega) g)

theorem theorem12_minus {k : Nat} (h : 1≤k) :
    Descent (linearWord (2*k+1)) (4*k+3) (4*k+5) 4 := by
  refine ⟨linearWord_isPetalWord _, by simp; omega, theorem12_rigid _ (by omega),
    fun _ => PetalDescent.fourFirstDecreaseIff h, ?_⟩
  obtain ⟨u,v,w,x,y,i,c,e,d,g,_,lu,lv,lw,lx,ly⟩ := PetalDescent.fourMoves k h
  have h₀ : (linearWord (2*k+1)).length ≤ 4*k+5 := by rw [linearWord_length]; omega
  refine ⟨y,?_,by omega⟩
  exact ((((Script.ins h₀ lu.le i).join (.cut lu.le c)).join (.ex lv.le e)).join
    (script_delete lw.le d)).join (script_delete (by omega) g)

/-- The lower direction is the cited small-unknot theorem. It is
weaker than assuming a characterization of all unknot words. -/
def SmallUnknots : Prop :=
  ∀ p : Word, IsPetalWord p → Same p [0] → p.length ≤ 7 → ReachableNonincreasing p [0]

theorem theorem13_host (hn : 9≤N) (o : N%2=1) :
    IsPetalWord (Omega.word N) ∧ (Omega.word N).length=N ∧
    Same (Omega.word N) [0] ∧ Rigid (Omega.word N) ∧
    HasExcess 1 (Omega.word N) 2 ∧
    ReachableWithInsertions (N+2) 1 (Omega.word N) [0] ∧
    (∀ B k, ReachableWithInsertions B k (Omega.word N) [0] → 1≤k) := by
  obtain ⟨h,e,_⟩ := hosts hn o
  obtain ⟨⟨u,hu,path⟩,_⟩ := min_insertions hn o
  change u = [0] at hu
  subst u
  exact ⟨h,e,path_same h path.bounded,PetalSmall.all_hosts_rigid hn o,
    excess_two hn o,path,fun _ _ => requires_insertion hn o⟩

theorem theorem13 (small : SmallUnknots) (o : N%2=1) :
    (∃ p : Word, IsPetalWord p ∧ p.length=N ∧ Same p [0] ∧
      ¬ReachableBounded N p [0]) ↔ 9≤N := by
  constructor
  · rintro ⟨p,hp,e,t,h⟩
    by_contra bad
    exact h ((small p hp t (by omega)).bounded (by omega))
  · intro b
    obtain ⟨hp,e,t,_⟩ := theorem13_host b o
    exact ⟨_,hp,e,t,fun h => by have := (peak_to_zero b o N).mp h; omega⟩

end HardPetal.MedJM
#print axioms HardPetal.MedJM.theorem11
#print axioms HardPetal.MedJM.theorem12_plus
#print axioms HardPetal.MedJM.theorem12_minus
#print axioms HardPetal.MedJM.theorem13_host
#print axioms HardPetal.MedJM.theorem13
