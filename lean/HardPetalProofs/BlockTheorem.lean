import BlockShort
import RigidCounts

/-! Theorem 1.4 in the word model. No hypothesis assumes that the
constructed word is minimal, rigid, or hard. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

def survivor (M : Nat) : Nat :=
  if M=9 then 0 else if M=11 then 10 else if M=13 then 12 else
    if M=15 then 10 else (M+13)/2

def carrier (M : Nat) (p : Word) : Word := inflate (survivor M) p (word M)

variable {M : Nat}

theorem hosts (hm : 9≤M) (odd : M%2=1) :
    IsPetalWord (word M) ∧ (word M).length=M ∧ survivor M<(word M).length := by
  have h : survivor M<M := by unfold survivor; repeat (first | omega | split)
  suffices e : IsPetalWord (word M) ∧ (word M).length=M from
    ⟨e.1,e.2,by rw [e.2]; exact h⟩
  by_cases a : M=9
  · subst M; exact ⟨(isPetalWordB_true_iff _).mp (by decide),rfl⟩
  by_cases b : M=11
  · subst M; exact ⟨(isPetalWordB_true_iff _).mp (by decide),rfl⟩
  by_cases c : M=15
  · subst M; exact ⟨(isPetalWordB_true_iff _).mp (by decide),rfl⟩
  simp only [word,a,b,c,↓reduceIte]
  split
  · exact ⟨plusWord_valid (by omega),by simp [plusWord]; omega⟩
  · exact ⟨minusWord_valid (by omega),by simp [minusWord]; omega⟩

theorem one (z : Nat) (q : Word) : inflate z [0] q = q := by
  induction q with
  | nil => rfl
  | cons x t ih =>
    change image z [0] x ++ inflate z [0] t=x::t
    rw [ih]
    unfold image
    split
    · rfl
    split
    · subst x; simp [raised]
    · simp

theorem carrier_safe (hp : IsPetalWord p) (safe : Safe p) (hm : 9≤M) (odd : M%2=1) :
    IsPetalWord (carrier M p) ∧ Safe (carrier M p) := by
  obtain ⟨hostVal,len,lt⟩ := hosts hm odd
  have rigid := PetalSmall.all_hosts_rigid hm odd
  by_cases hn : 1<p.length
  · obtain ⟨h,t⟩ := at_height hp hn safe hostVal (by omega) rigid lt
    exact ⟨h,t _ (.refl _)⟩
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show p.length=1 by have := hp.2.1; omega)
  have e : x=0 := by have h := hp.mem_lt (x:=x) (by simp); simp at h; omega
  subst x
  rw [carrier,one]
  refine ⟨hostVal,fun y path => ?_⟩
  obtain ⟨r,s,b,_,rfl⟩ := rigid.component hostVal path
  rw [orbitWord_length]

theorem carrier_path (hp : IsPetalWord p) (hm : 9≤M) (odd : M%2=1)
    (hv : IsPetalWord (carrier M p)) : once (carrier M p) p := by
  by_cases a : M=9
  · subst M; exact nine hp hv
  by_cases b : M=11
  · subst M; exact eleven hp hv
  by_cases c : M=13
  · subst M; exact thirteen hp
  by_cases d : M=15
  · subst M; exact fifteen hp
  simp only [carrier,survivor,word,a,b,c,d,↓reduceIte]
  split
  · let t := M/4-4
    rw [show M/4=t+4 by unfold t; omega,show (M+13)/2=2*t+5+10 by unfold t; omega]
    exact plus_carry hp t
  · let t := (M+1)/4-5
    rw [show (M+1)/4=t+5 by unfold t; omega,show (M+13)/2=2*t+6+10 by unfold t; omega]
    exact minus_carry hp t

theorem Safe.cost (s : Safe u) (h : IsPetalWord u) (lt : v.length<u.length)
    {B : Nat} (path : ReachableBounded B u v) : u.length+2≤B := by
  by_contra bad
  have b := path.mono (show B≤u.length+1 by omega)
  have even : ∀ {x y : Word}, IsPetalWord x → ReachableBounded (u.length+1) x y →
      ReachableBounded u.length x y := by
    intro x y hx g
    induction g with
    | refl => exact .refl _ (by have := h.1; have := hx.1; omega)
    | step _ _ _ _ e _ ih =>
      exact .step _ _ _ (by have := h.1; have := hx.1; omega) e (ih (e.preserves_isPetalWord hx))
  exact (Nat.not_le.mpr lt) (s _ (even h b))

theorem theorem14 (hp : IsPetalWord p) (safe : Safe p) (bound : p.length+8≤N) (odd : N%2=1) :
    ∃ w : Word, w=carrier (N-p.length+1) p ∧ IsPetalWord w ∧ w.length=N ∧
      (∀ B v, v.length<N → ReachableBounded B w v → N+2≤B) ∧
      ReachableWithInsertions (N+2) 1 w p ∧ HasExcess p.length w 2 ∧
      (∀ B k v, v.length<N → ReachableWithInsertions B k w v → 1≤k) := by
  let M := N-p.length+1
  have hm : 9≤M := by dsimp [M]; omega
  have o : M%2=1 := by have := hp.1; dsimp [M]; omega
  obtain ⟨val,len,lt⟩ := hosts hm o
  obtain ⟨good,lock⟩ := carrier_safe hp safe hm o
  have path := carrier_path hp hm o good
  have l : (carrier M p).length=N := by rw [carrier,size val lt,len]; dsimp [M]; omega
  refine ⟨_,rfl,good,l,fun B v small g => ?_,?_,?_,?_⟩
  · exact l ▸ lock.cost good (by omega : v.length<(carrier M p).length) g
  · unfold once at path; rw [l] at path; exact path
  · exact HasLeastPeak.of_odd_cap good.1 good rfl (ReachableWithInsertions.bounded path)
      (fun v hv h => by have := lock _ h; omega)
  · intro B k v small g
    change ReachableWithInsertions B k (carrier M p) v at g
    have := lock.cost good (by omega : v.length<(carrier M p).length) g.bounded_by_count
    omega

end HardPetal.Block
#print axioms HardPetal.Block.carrier_safe
#print axioms HardPetal.Block.carrier_path
#print axioms HardPetal.Block.theorem14
