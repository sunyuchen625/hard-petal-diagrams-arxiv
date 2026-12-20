import Trace
import TripleMove
import RigidTransfer

/-! The ordinary path and the path obtained by contracting exactly the
first three moves are recovered from the same Opening certificate. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega HardPetal.Shield
variable {p q u : Word} {B N M : Nat}

theorem X.plain (g : X p q) (cap : p.length≤B) : Plain B p q := by
  obtain ⟨_,_,a,b,c⟩ := g
  have := cyclicEq_length a
  have := xMoveAtZero_length b
  exact (Shield.cut a cap).trans (.cons (by omega) (.exchange b) (Shield.cut c (by omega)))

theorem Down.plain (h : Down p q) (cap : p.length≤B) : Plain B p q := by
  induction h with
  | cut e => exact Shield.cut e cap
  | drop g =>
    obtain ⟨_,_,a,b,c⟩ := g
    have := cyclicEq_length a
    have := tMinusAtHead_length b
    exact (Shield.cut a cap).trans (.cons (by omega) (.delete b) (Shield.cut c (by omega)))
  | trans f _ i j => exact (i cap).trans (j (f.le.trans cap))

theorem Opening.contract (op : Opening p q) :
    ∃ a b c, CyclicEq p a ∧ Triple a b ∧ X b c ∧ Down c q := by
  obtain ⟨a,b,c,d,w,r,ins,⟨e,f,g,h,i⟩,⟨s,t,j,k,l⟩,u,tail⟩:=op
  exact ⟨a,d,w,r,⟨b,e,f,s,t,ins,g,h,cyclicEq_trans i j,k,l⟩,u,tail⟩

theorem Opening.once (op : Opening p q) : Once p.length p q := by
  obtain ⟨a,b,c,h,x,y,t⟩:=op.contract
  have l:=cyclicEq_length h
  have r:=x.expand.1
  have m:=y.plain (show b.length≤p.length by omega)
  exact ⟨a,b,Shield.cut h le_rfl,x,m.trans (t.plain m.last)⟩

theorem ordinary_path (hp : IsPetalWord p) (hm : 9≤M) (odd : M%2=1) :
    Opening (anchored (survivor M) p (word M)) p := by
  by_cases a : M=9
  · subst M; exact nine hp
  by_cases b : M=11
  · subst M; exact eleven hp
  by_cases c : M=13
  · subst M; exact thirteen hp
  by_cases d : M=15
  · subst M; exact fifteen hp
  simp only [survivor,Omega.word,a,b,c,d,↓reduceIte]
  split
  · let t := M/4-4
    rw [show M/4=t+4 by unfold t; omega,show (M+13)/2=2*t+5+10 by unfold t; omega]
    exact plus_path hp t
  · let t := (M+1)/4-5
    rw [show (M+1)/4=t+5 by unfold t; omega,show (M+13)/2=2*t+6+10 by unfold t; omega]
    exact minus_path hp t

theorem rigid_host (hp : IsPetalWord p) (rigid : Rigid p)
    (hm : 9≤M) (odd : M%2=1) : Rigid (carrier M p) := by
  obtain ⟨h,l,z⟩:=hosts hm odd
  have g:=PetalSmall.all_hosts_rigid hm odd
  by_cases k : 1<p.length
  · exact (rigid_replacement hp rigid k h g (by omega) z).2
  obtain ⟨x,rfl⟩:=List.length_eq_one_iff.mp (show p.length=1 by have:=hp.2.1; omega)
  have e : x=0 := by have a:=hp.mem_lt (x:=x) (by simp); simp at a; omega
  subst x
  rw [carrier,Block.one]
  exact g

/-- The word-level fixed-cut assertion in 1.4, with its S1 refinement.
The origin is chosen in the witness. It is never changed during the path.
The bounds on all shorter words allow the entire symmetry group. -/
theorem theorem14_fixed (hp : IsPetalWord p) (safe : Safe p)
    (bound : p.length+8≤N) (odd : N%2=1) :
    ∃ w : Word, w=anchored (survivor (N-p.length+1)) p (word (N-p.length+1)) ∧
      IsPetalWord w ∧ w.length=N ∧ (Rigid p → Rigid w) ∧
      (∀ B v, v.length<N → ReachableBounded B w v → N+2≤B) ∧
      Opening w p ∧ Counts w p 1 2 ((N+2-p.length)/2) ∧ Plain (N+2) w p ∧ ReachableWithInsertions (N+2) 1 w p ∧
      HasExcess p.length w 2 ∧
      (∀ B k v, v.length<N → ReachableWithInsertions B k w v → 1≤k) ∧
      (∃ a b c, CyclicEq w a ∧ Triple a b ∧ X b c ∧ Down c p) ∧ Once N w p ∧ Enlarged N w p := by
  let M:=N-p.length+1
  have hm : 9≤M := by unfold M; omega
  have o : M%2=1 := by have:=hp.1; unfold M; omega
  obtain ⟨hv,len,lt⟩:=hosts hm o
  obtain ⟨val,lock⟩:=carrier_safe hp safe hm o
  let w:=anchored (survivor M) p (word M)
  have r : Recut (carrier M p) w := initial_recut hp hv lt val
  have good:=r.petal val
  have sec:=lock.step (reach_recut r le_rfl) r.length
  have l : w.length=N := by rw [r.length,carrier,size hv lt,len]; unfold M; omega
  have op : Opening w p := ordinary_path hp hm o
  have once : Once N w p := by rw [← l]; exact op.once
  refine ⟨w,rfl,good,l,fun h => recut_rigid val (rigid_host hp h hm o) r,?_,
    op,?_,once.expand,?_,?_,?_,op.contract,once,once.enlarged⟩
  · intro B v s g
    exact l ▸ sec.cost good (by omega : v.length<w.length) g
  · rw [← l]; exact op.counts
  · rw [← l]; exact op.count
  · exact HasLeastPeak.of_odd_cap good.1 good rfl op.count.bounded
      (fun v hv h => by have := sec _ h; omega)
  · intro B k v small g
    change ReachableWithInsertions B k w v at g
    have := sec.cost good (by omega : v.length<w.length) g.bounded_by_count
    omega

end HardPetal.Fixed
#print axioms HardPetal.Fixed.Opening.contract
#print axioms HardPetal.Fixed.ordinary_path
#print axioms HardPetal.Fixed.theorem14_fixed
