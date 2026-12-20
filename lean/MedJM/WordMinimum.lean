import Reversible

namespace HardPetal.MedJM
variable {p q : Word} {n N H e : ℕ}

/-- Minimum over the whole equivalence class, including words requiring
an arbitrarily high peak to be reached. -/
theorem attainable (h : IsPetalWord p) : ∃ q, Same p q ∧ Minimum q ∧ Attains p q.length := by
  classical
  have a : ∃ n, ∃ q : Word, Same p q ∧ q.length=n := ⟨_,p,.refl _,rfl⟩
  obtain ⟨q,t,r⟩ := Nat.find_spec a
  obtain ⟨B,g⟩ := unbounded t h
  refine ⟨q,t,⟨(associated t).mp h,?_⟩,B,q,rfl,g⟩
  intro z _ s
  rw [r]
  exact Nat.find_min' a ⟨z,.trans _ _ _ t s,rfl⟩

theorem Exact.of_min (t : Same p q) (u : Minimum q) (b : HasExcess q.length p e) :
    Exact p q.length e :=
  ⟨(associated t).mpr u.1,fun r h v => u.2 r h (.trans _ _ _ (.symm _ _ t) v),b⟩

def Hard (p : Word) := ∃ n e, Exact p n e ∧ 0<e

theorem hard_criterion (h : IsPetalWord p) :
    Hard p ↔ ¬∃ q, Minimum q ∧ ReachableBounded p.length p q := by
  constructor
  · rintro ⟨n,e,z,k⟩ t
    have := (z.peak p.length).mp t
    omega
  · intro j
    obtain ⟨q,t,u,a⟩ := attainable h
    obtain ⟨b,v⟩ := achieved a
    obtain ⟨r,s,l⟩ := (v b).mpr le_rfl
    have z : p.length<b := by
      by_contra! g
      have m := path_same h l
      have y : Minimum r := ⟨l.preserves_isPetalWord h,fun w f d =>
        s ▸ u.2 w f (.trans _ _ _ (.symm _ _ t) (.trans _ _ _ m d))⟩
      exact j ⟨r,y,l.mono g⟩
    refine ⟨_,b-p.length,.of_min t u ?_,by omega⟩
    rw [HasExcess,show p.length+(b-p.length)=b by omega]
    exact v

theorem hard_descent (w : Descent p N H e) (l : N<H) : Hard p := by
  obtain ⟨h,size,_,cap,q,r,t⟩ := w
  rw [hard_criterion h]
  rintro ⟨u,a,v⟩
  have z := r.plain.bounded
  have b := a.2 q (z.preserves_isPetalWord h)
    (.trans _ _ _ (.symm _ _ (path_same h v)) (path_same h z))
  have := (cap p.length).mp ⟨u,v,by omega⟩
  omega

/-- All hardness assertions in Theorem 1.2, without an assumed
minimum-length formula or a reachability premise. -/
theorem doubling_hard :
    Minimum (linearWord 2) ∧ ∀ n, 3≤n → Hard (linearWord n) := by
  refine ⟨minimum_five,fun n l => ?_⟩
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with t|t
  · exact (congrArg (fun i => Hard (linearWord i)) t).mpr
      (hard_descent (theorem12_plus (by omega)) (by omega))
  · exact (congrArg (fun i => Hard (linearWord i)) t).mpr
      (hard_descent (theorem12_minus (by omega)) (by omega))

theorem hard_unknot (o : N%2=1) :
    (∃ p : Word, IsPetalWord p ∧ p.length=N ∧ Same p [0] ∧ Hard p) ↔ 9≤N := by
  rw [←unknot_threshold o]
  have z : Minimum [0] := ⟨(isPetalWordB_true_iff _).mp (by decide),fun _ h _ => h.2.1⟩
  constructor
  · rintro ⟨p,h,l,t,b⟩
    exact ⟨p,h,l,t,fun r => (hard_criterion h).mp b ⟨_,z,by rwa [l]⟩⟩
  · rintro ⟨p,h,l,t,b⟩
    refine ⟨p,h,l,t,(hard_criterion h).mpr ?_⟩
    rintro ⟨q,u,r⟩
    have y := u.2 _ z.1 (.trans _ _ _ (.symm _ _ (path_same h r)) t)
    have := u.1.2.1
    rw [singleton u.1 (le_antisymm y this),l] at r
    exact b r

end HardPetal.MedJM
#print axioms HardPetal.MedJM.doubling_hard
#print axioms HardPetal.MedJM.hard_unknot
